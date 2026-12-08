-- Prove2me | Theorems.hex_07.hex_15.Thm_WellCondMPF_theorem_1
-- name    : WellCondMPF.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:40.761183+00:00
-- url     : https://prove2.me/theorems/0715fb2c-041f-56bc-b392-c93321cbef71
-- title:
--   Theorem 1 (well-conditioned multiproduct formulas: $\|\vec k\|_1\le Cm^2\log m$, $\|\vec a\|_1\le C\log m$)
-- statement:
--   There is an absolute constant $C>0$ such that for every $m\ge2$ there is an order-$2m$ multiproduct formula — positive integer exponents $k_1,\dots,k_M$ and real coefficients $a_1,\dots,a_M$ solving the Vandermonde system (4), i.e. $\sum_ja_j=1$ and $\sum_ja_jk_j^{-2l}=0$ for $1\le l\le m-1$ — with query cost and condition number
--
--   $$\|\vec k\|_1=\sum_jk_j\le C\,m^2\log m,\qquad \|\vec a\|_1=\sum_j|a_j|\le C\log m.$$
--
--   Differences from the source:
--   - reading: ‖k‖_1 ∈ O(m² log m) and ‖a‖_1 ∈ O(log m) for order-2m formulas → one constant C > 0, chosen before m, such that for every m ≥ 2 one formula satisfies both bounds; reason: the O(·) are asymptotic in m with absolute constants (the paper's construction is uniform in m); m ≥ 2 because at m = 1, log 1 = 0 while ‖a‖_1 ≥ |Σ_j a_j| = 1, so no bound C log m holds there
--   - reading: order-2m multiproduct formula Eq. (3) → positive integer exponents k_j and real a_j solving the m rows of system (4) (IsMPF); reason: the paper reduces the order condition of Eq. (3) to system (4) on p. 2 ('all lower order error terms may be canceled by choices of coefficients a_j that solve' (4))
-- source:
--   Low, Kliuchnikov, Wiebe, Well-conditioned multiproduct Hamiltonian simulation, arXiv:1907.11679v2, Theorem 1, p. 3

import Mathlib
import Definitions.hex_18.hex_00.Def_WellCondMPF_Multiproduct

set_option autoImplicit false

namespace WellCondMPF

/-- **Theorem 1** (well-conditioned multiproduct formulas; arXiv:1907.11679v2, Theorem 1, p. 3).
There is an absolute constant `C > 0` such that for every `m ≥ 2` there is an order-`2m`
multiproduct formula — positive integer exponents `k_1, …, k_M` and real coefficients
`a_1, …, a_M` solving system (4) — with query cost `‖k‖_1 = Σ_j k_j ≤ C m² log m` and
condition number `‖a‖_1 = Σ_j |a_j| ≤ C log m`. -/
theorem theorem_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m →
      ∃ (M : ℕ) (k : Fin M → ℕ) (a : Fin M → ℝ),
        IsMPF m k a ∧
        (queryCost k : ℝ) ≤ C * (m : ℝ) ^ 2 * Real.log m ∧
        condNum a ≤ C * Real.log m := by sorry

end WellCondMPF
