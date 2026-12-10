# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s even-index congruence conjecture for OEIS A232686

## Original statement

    Let $A(x)\in\mathbb{Q}[[x]]$ be a formal power series satisfying
    $$
    A(0)=1,\qquad A'(x)=\bigl(A(xA'(x))\bigr)^2.
    $$
    For $m\ge 0$, put $a(m)=m!\,[x^m]A(x)$. Hanna conjectured that for every such $A$ and every integer $n\ge 0$, the value $a(2n)$ is an integer and
    $$
    a(2n)\equiv 2^n\pmod{2^{n+1}}.
    $$

## Source or original work

    Paul D. Hanna, The On-Line Encyclopedia of Integer Sequences, A232686, fifth assertion under “CONJECTURES” in COMMENTS.

## Definitions and assumptions

    The indices are nonnegative integers. The derivative $A'$ is formal, and $[x^m]$ extracts the ordinary coefficient. The product $xA'(x)$ has zero constant coefficient, so formal substitution is defined. The congruence is taken in $\mathbb{Z}$.
