-- Prove2me | Theorems.hex_27.hex_10.Thm_TrotterError_proposition_J_2
-- name    : TrotterError.proposition_J_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:05:46.775259+00:00
-- url     : https://prove2.me/theorems/2710a18e-e60a-551f-bf0a-212a964ee5aa
-- title:
--   Proposition J.2 — fourth-order Suzuki, three summands: ‖S₄(t) − e^{−itH}‖ ≤ t⁵ Σ_{i,j,k,l,m} c_{ijklm}‖[H_i,[H_j,[H_k,[H_l,H_m]]]]‖, c from Table 2
-- statement:
--   Let $H=H_1+H_2+H_3$ with Hermitian summands, $t\ge0$, and $S_4$ the fourth-order Suzuki formula (14). Then
--   $$\|S_4(t)-e^{-itH}\|\le t^5\sum_{i,j,k,l,m=1}^{3}c_{i,j,k,l,m}\big\|[H_i,[H_j,[H_k,[H_l,H_m]]]]\big\|,$$
--   with $c_{i,j,k,l,m}$ the 81 printed coefficients of Table 2 (p. 75) and $c=0$ for the tuples Table 2 does not list.
--
--   Differences from the source:
--   - reading: H a Hamiltonian with summands H_γ → every summand H_γ Hermitian; real-time evolution e^{−itH} = exp(t(−iH)); reason: standing assumption of Section 5 and Appendix J (pp. 37, 70): H and its summands are Hermitian
--   - reading: coefficients c_{i,j,k,l,m} given by Table 2 → the 81 listed entries as exact rationals N/10000; c = 0 for the 162 tuples not listed; reason: Table 2 lists exactly the tuples with (l, m) ∈ {(2,1), (3,1), (3,2)}; the others are 0 or repeat a listed commutator up to sign ([H_l,H_l] = 0, [H_m,H_l] = −[H_l,H_m]), so the bound as printed sums the table
--   - encoding: operators on a finite-dimensional Hilbert space, spectral norm → complex square matrices `Op ι = Matrix ι ι ℂ` over a finite index type, Mathlib's L2 operator norm (`Matrix.Norms.L2Operator`); summands, stages and other indices 0-based (`Fin Γ`); reason: Section 2.1 (p. 9) fixes exactly this setting; 0-based indices are a relabelling
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Proposition J.2, p. 74

import Definitions.hex_bb.hex_43.Def_TrotterError_Suzuki
import Definitions.hex_9b.hex_b2.Def_TrotterError_Table2

open scoped Matrix.Norms.L2Operator

namespace TrotterError

/-- **Proposition J.2** (Trotter error bound for the fourth-order Suzuki formula with three
summands), arXiv:1912.08854v3, p. 74. Let `H = H_1 + H_2 + H_3` be a Hamiltonian (Hermitian
summands), `t ≥ 0`, and `S₄(t)` the fourth-order Suzuki formula (14). Then
`‖S₄(t) − e^{−itH}‖ ≤ t⁵ Σ_{i,j,k,l,m=1}^{3} c_{i,j,k,l,m} ‖[H_i, [H_j, [H_k, [H_l, H_m]]]]‖` (320),
with the coefficients `c_{i,j,k,l,m}` of Table 2 (p. 75; `0` for tuples not in the table). -/
theorem proposition_J_2 {ι : Type} [Fintype ι] [DecidableEq ι] (H : Fin 3 → Op ι)
    (hH : ∀ γ, (H γ).IsHermitian) (t : ℝ) (ht : 0 ≤ t) :
    ‖S4 H t - U t (∑ γ, H γ)‖ ≤
      t ^ 5 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        ((table2 i j k l m : ℚ) : ℝ) * ‖comm (H i) (comm (H j) (comm (H k) (comm (H l) (H m))))‖ := by sorry

end TrotterError
