-- Prove2me | Theorems.hex_26.hex_32.Thm_ProperEqExtensive_Sec22_pl_value_bound
-- name    : ProperEqExtensive.Sec22.pl_value_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:27:49.104312+00:00
-- url     : https://prove2.me/theorems/263235da-9b04-5718-a90d-f8e2751c394f
-- title:
--   Piecewise linear circuits have singly exponential gate values
-- statement:
--   Piecewise linear circuits cannot repeatedly square: their gate values grow at most singly exponentially.
--
--   Let $C$ be a well-formed piecewise linear arithmetic circuit, i.e. every multiplication gate has a constant gate as one of its operands. Let $Q\ge1$ bound the absolute values of all rational constants in $C$. For every input assignment with all inputs in $[-1,1]$, the value $v_j$ of the gate at position $j$ satisfies
--
--   $$
--   |v_j|\le(2Q)^{\,j+1}.
--   $$
--
--   Gates beyond the end of the circuit are read as $0$.
--
--   The source remarks in Section 2.2 that a general arithmetic circuit can compute $2^{2^n}$ with about $n$ gates by repeated squaring, and that "piecewise linearity conditions prohibit repeated squaring, and thus allow efficient computation". This theorem is the quantitative form of that remark for piecewise linear circuits. The values have magnitude at most $(2Q)^{j+1}$, so their integer parts have $O(j\log Q)$ bits, compared with $2^n+1$ bits for the output $2^{2^n}$ of the repeated-squaring circuit with $n+1$ gates.
--
--   **Formalization Note** The circuit is `Circuit` from the platform definition `ProperEqExtensive_Circuit`, with `Circuit.IsPL` and `Circuit.WellFormed`, and gate values `C.values inp`. Inputs are given as an arbitrary assignment $\mathbb N\to\mathbb R$ bounded by $1$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2, p. 6 (PDF p. 8): 'both the multilinearity and piecewise linearity conditions prohibit repeated squaring, and thus allow efficient computation of the resulting circuits'.

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.Sec22

open ProperEqExtensive

theorem pl_value_bound (C : Circuit) (hW : C.WellFormed) (hPL : C.IsPL) (Q : ℝ) (hQ1 : 1 ≤ Q)
    (hQ : ∀ q : ℚ, Gate.const q ∈ C.gates → |(q : ℝ)| ≤ Q) (inp : ℕ → ℝ)
    (hinp : ∀ k, |inp k| ≤ 1) (j : ℕ) :
    |(C.values inp).getD j 0| ≤ (2 * Q) ^ (j + 1) := by sorry

end ProperEqExtensive.Sec22
