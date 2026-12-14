import Target
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open PowerSeries Finset

noncomputable def hc (F : PowerSeries ℚ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * coeff n F

noncomputable def hd (F : PowerSeries ℚ) := derivative (R := ℚ) F

noncomputable def hy (F : PowerSeries ℚ) := X * hd F

noncomputable def hb (A : PowerSeries ℚ) (m k : ℕ) :=
  hc (((hd^[m]) A).subst (hy A)) k

theorem hcd (F : PowerSeries ℚ) (n : ℕ) : hc (hd F) n = hc F (n+1) := by
  simp only [hc, hd, coeff_derivative, Nat.factorial_succ]
  push_cast
  ring

theorem hcm (F G : PowerSeries ℚ) (n : ℕ) :
    hc (F * G) n = ∑ i ∈ range (n+1), (n.choose i : ℚ) * hc F i * hc G (n-i) := by
  unfold hc
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i F * coeff j G), Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [← Nat.choose_mul_factorial_mul_factorial h]
  push_cast
  ring

theorem hb0 (A : PowerSeries ℚ) (m : ℕ) : hb A m 0 = hc A m := by
  have h : MvPowerSeries.constantCoeff (hy A) = 0 := by
    change PowerSeries.constantCoeff (X * hd A) = 0
    simp
  have aux (F : PowerSeries ℚ) (k : ℕ) : hc (hd^[k] F) 0 = hc F k := by
    induction k generalizing F with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, ih, hcd]
  rw [← aux A m]
  unfold hb hc
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, coeff_zero_eq_constantCoeff]
  exact constantCoeff_subst_of_constantCoeff_zero h _

theorem hbStep (A : PowerSeries ℚ) (m k : ℕ) :
    hb A m (k+1) = ∑ j ∈ range (k+1),
      ((k.choose j * (j+1) : ℕ) : ℚ) * hc A (j+1) * hb A (m+1) (k-j) := by
  have h : MvPowerSeries.constantCoeff (hy A) = 0 := by
    change PowerSeries.constantCoeff (X * hd A) = 0
    simp
  have hy' (j : ℕ) : hc (hd (hy A)) j = (j+1 : ℚ) * hc A (j+1) := by
    rw [hcd, show hc A (j+1) = hc (hd A) j from (hcd _ _).symm]
    simp only [hc, hy, coeff_succ_X_mul, Nat.factorial_succ]
    push_cast
    ring
  unfold hb
  rw [← hcd, show hd (((hd^[m]) A).subst (hy A)) =
      hd (hy A) * ((hd^[m+1]) A).subst (hy A) by
        rw [Function.iterate_succ_apply', mul_comm]
        exact derivative_subst (HasSubst.of_constantCoeff_zero h), hcm]
  apply sum_congr rfl
  intro j _
  rw [hy']
  push_cast
  ring

theorem hcStep (A : PowerSeries ℚ) (ha : hannaA232686IsSeries A) (n : ℕ) :
    hc A (n+2) = ∑ i ∈ range (n+1),
      2 * (n.choose i : ℚ) * hb A 0 i * hb A 0 (n+1-i) := by
  let B := A.subst (hy A)
  have e : hd A = B * B := by rw [← pow_two]; exact ha.2
  have e' : hd (hd A) = B * hd B + B * hd B := by
    rw [e]
    simp only [hd, Derivation.leibniz, smul_eq_mul]
  rw [← hcd, ← hcd, e']
  have add (P Q : PowerSeries ℚ) : hc (P+Q) n = hc P n + hc Q n := by
    simp [hc, mul_add]
  rw [add, hcm, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [hcd, show n-i+1 = n+1-i by omega]
  change _ = 2 * (n.choose i : ℚ) * hc B i * hc B (n+1-i)
  ring

-- r records the parity after removing the guaranteed power of two.
def HBit (n : ℕ) (x : ℚ) (r : ℕ) : Prop :=
  ∃ z : ℕ, x = 2^(n/2) * (z : ℚ) ∧ z % 2 = r % 2

def hbit (n k : ℕ) : ℕ :=
  if n % 2 = 0 then if k % 4 = 3 then 0 else 1
  else if n = 1 ∨ (n = 3 ∧ k < 3) ∨ (n = 5 ∧ k = 3) then 1 else 0

theorem hsum {n : ℕ} {x : ℕ → ℚ} {r : ℕ → ℕ} {s : Finset ℕ}
    (h : ∀ j ∈ s, HBit n (x j) (r j)) :
    HBit n (∑ j ∈ s, x j) (∑ j ∈ s, r j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u, hu, pu⟩ := h a (by simp)
    obtain ⟨v, hv, pv⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    refine ⟨u+v, ?_, ?_⟩
    · rw [sum_insert ha, hu, hv, Nat.cast_add, mul_add]
    · rw [sum_insert ha]
      omega

theorem hprod {n i j r t u c e : ℕ} {x y : ℚ}
    (hx : HBit i x r) (hy' : HBit j y t)
    (h : n/2 ≤ e + i/2 + j/2)
    (par : (if n/2 = e + i/2 + j/2 then c % 2 * (r%2) * (t%2) else 0) % 2 = u%2) :
    HBit n ((2:ℚ)^e * c * x * y) u := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb'⟩ := hy'
  let d := e+i/2+j/2-n/2
  refine ⟨2^d * (c*a*b), ?_, ?_⟩
  · push_cast
    have eq : (2:ℚ)^(n/2) * 2^d = 2^e * 2^(i/2) * 2^(j/2) := by
      simp only [← pow_add]
      congr 1
      unfold d
      omega
    rw [← mul_assoc ((2:ℚ)^(n/2)) (2^d), eq]
    ring
  · split at par
    · have : d = 0 := by unfold d; omega
      rw [this, pow_zero, one_mul, Nat.mul_mod, Nat.mul_mod c a, ha, hb',
        Nat.mod_mul_mod]
      exact par
    · obtain ⟨l, hl⟩ : ∃ l, d = l+1 := ⟨d-1, by unfold d; omega⟩
      rw [hl, pow_succ, mul_assoc, mul_left_comm, Nat.mul_mod_right]
      exact par

theorem hchoose (k : ℕ) : k.choose 2 % 2 = if k%4 ≥ 2 then 1 else 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    change (k + k.choose 2) % 2 = _
    split at ih <;> split <;> omega

theorem hdiag (i : ℕ) : hbit i i =
    if i%2 = 0 ∨ i = 1 then 1 else 0 := by
  unfold hbit
  split_ifs <;> omega

theorem hparA (n i : ℕ) (hi : i ≤ n) :
    (if (n+2)/2 = 1 + i/2 + (n+1-i)/2 then
      n.choose i % 2 * (hbit i i % 2) * (hbit (n+1-i) (n+1-i) % 2) else 0) % 2 =
      (if i=n then hbit (n+2) 0 else 0)%2 := by
  rw [hdiag, hdiag]
  by_cases e : i = n
  · subst i
    rw [Nat.choose_self]
    unfold hbit
    simp only [Nat.add_sub_cancel_left, Nat.reduceMod, one_mul]
    split_ifs <;> simp_all; omega
  by_cases f : i = 1
  · subst i
    rw [Nat.choose_one_right]
    split_ifs <;> simp_all only [Nat.reduceMod, mul_one, mul_zero, Nat.mod_mod]; omega
  split_ifs <;> simp only [Nat.reduceMod, mul_one, mul_zero, Nat.mod_mod]; omega

def hterm (n k j : ℕ) : ℕ :=
  (if j=0 then hbit n k else 0) +
  (if j=2 then (if k%4 ≥ 2 then hbit (n-2) (k-2) else 0) else 0)

theorem hparB (n k j : ℕ) (hk : k < n) (hj : j ≤ k) :
    (if n/2 = 0 + (j+1)/2 + (n-j)/2 then
      (k.choose j * (j+1)) % 2 * (hbit (j+1) 0 % 2) *
        (hbit (n-j) (k-j) % 2) else 0) % 2 = hterm n k j % 2 := by
  by_cases hz : j = 0
  · subst j
    simp [hterm, hbit]
  by_cases ht : j = 2
  · subst j
    have he : n/2 = 0 + (2+1)/2 + (n-2)/2 := by omega
    rw [ite_eq_left he, Nat.mul_mod (k.choose 2) (2+1), hchoose]
    rw [show hbit (2+1) 0 = 1 by decide]
    unfold hterm
    split_ifs <;> simp_all
  have hh : (k.choose j * (j+1)) % 2 * (hbit (j+1) 0 % 2) = 0 := by
    by_cases ho : (j+1)%2 = 0
    · rw [Nat.mul_mod, ho]; simp
    have hb' : hbit (j+1) 0 = 0 := by simp [hbit, ho]; omega
    simp [hb']
  simp [hh, hterm, hz, ht]

theorem hnext (n k : ℕ) (hk : k < n) :
    (∑ j ∈ range (k+1), hterm n k j)%2 = hbit n (k+1)%2 := by
  unfold hterm
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp only [mem_range, Nat.zero_lt_succ, ite_true]
  by_cases h : k%4 ≥ 2
  · rw [ite_eq_left h, ite_eq_left (show 2 < k+1 by omega)]
    unfold hbit
    split_ifs <;> omega
  · simp only [ite_eq_right h, ite_self, add_zero]
    unfold hbit
    split_ifs <;> omega

theorem hbits (A : PowerSeries ℚ) (ha : hannaA232686IsSeries A) (n : ℕ) :
    ∀ k ≤ n, HBit n (hb A (n-k) k) (hbit n k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have base : HBit n (hc A n) (hbit n 0) := by
      have az : hc A 0 = 1 := by simp [hc, coeff_zero_eq_constantCoeff, ha.1]
      match n with
      | 0 => exact ⟨1, by simp [az], by decide⟩
      | 1 =>
        have h0 : PowerSeries.constantCoeff (A.subst (hy A)) = (1 : ℚ) := by
          have z : MvPowerSeries.constantCoeff (hy A) = 0 := by
            change PowerSeries.constantCoeff (X * hd A) = 0
            simp
          change MvPowerSeries.constantCoeff _ = _
          rw [constantCoeff_subst_of_constantCoeff_zero z, ha.1, map_one]
        refine ⟨1, ?_, by decide⟩
        rw [← hcd, show hd A = (A.subst (hy A))^2 from ha.2]
        simp [hc, coeff_zero_eq_constantCoeff, h0]
      | l+2 =>
        rw [hcStep A ha l]
        have hh (i : ℕ) (hi : i ≤ l) :
            HBit (l+2) (2 * (l.choose i : ℚ) * hb A 0 i * hb A 0 (l+1-i))
              (if i=l then hbit (l+2) 0 else 0) := by
          have aux (j : ℕ) (hj : j < l+2) : HBit j (hb A 0 j) (hbit j j) := by
            simpa only [Nat.sub_self] using ih j hj j le_rfl
          simpa only [pow_one] using hprod (n:=l+2) (c:=l.choose i) (e:=1)
            (aux i (by omega)) (aux (l+1-i) (by omega)) (by omega) (hparA l i hi)
        have hs := hsum (s:=range (l+1)) (r:=fun i => if i=l then hbit (l+2) 0 else 0)
          (x:=fun i => 2 * (l.choose i : ℚ) * hb A 0 i * hb A 0 (l+1-i))
          (fun i hi => hh i (Nat.le_of_lt_succ (mem_range.mp hi)))
        simpa only [sum_ite_eq', mem_range, Nat.lt_succ_self, ite_true] using hs
    intro k
    induction k with
    | zero => simpa only [Nat.sub_zero, hb0] using fun _ : 0 ≤ n => base
    | succ k prev =>
      intro hk
      rw [hbStep]
      have hh (j : ℕ) (hj : j ≤ k) :
          HBit n (((k.choose j * (j+1) : ℕ) : ℚ) * hc A (j+1) *
            hb A (n-(k+1)+1) (k-j)) (hterm n k j) := by
        have hj' : HBit (j+1) (hc A (j+1)) (hbit (j+1) 0) := by
          by_cases e : j+1 = n
          · rw [e]; exact base
          simpa only [Nat.sub_zero, hb0] using ih (j+1) (by omega) 0 (by omega)
        have hv : HBit (n-j) (hb A (n-(k+1)+1) (k-j)) (hbit (n-j) (k-j)) := by
          rw [show n-(k+1)+1 = (n-j)-(k-j) by omega]
          by_cases e : j = 0
          · subst j; simpa only [Nat.sub_zero] using prev (by omega)
          exact ih (n-j) (by omega) (k-j) (by omega)
        simpa only [pow_zero, one_mul] using hprod (n:=n) (c:=k.choose j * (j+1))
          (e:=0) hj' hv (by omega) (hparB n k j hk hj)
      have hs := hsum (s:=range (k+1)) (r:=hterm n k)
        (x:=fun j => ((k.choose j * (j+1) : ℕ) : ℚ) * hc A (j+1) *
          hb A (n-(k+1)+1) (k-j))
        (fun j hj => hh j (Nat.le_of_lt_succ (mem_range.mp hj)))
      obtain ⟨z, hz, hp⟩ := hs
      exact ⟨z, hz, hp.trans (hnext n k hk)⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro A ha n
  have h := hbits A ha (2*n) 0 (by omega)
  rw [Nat.sub_zero, hb0, show hbit (2*n) 0 = 1 by simp [hbit]] at h
  obtain ⟨z, hz, hp⟩ := h
  rw [show 2*n/2 = n by omega] at hz
  refine ⟨(2:ℤ)^n * z, ?_, ?_⟩
  · push_cast
    exact hz
  · have eq : (z : ℤ) = 1 + 2 * (↑(z/2) : ℤ) := by omega
    refine ⟨↑(z/2), ?_⟩
    rw [eq, pow_succ]
    ring
