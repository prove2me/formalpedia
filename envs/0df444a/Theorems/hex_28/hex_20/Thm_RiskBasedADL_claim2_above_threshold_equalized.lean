-- Prove2me | Theorems.hex_28.hex_20.Thm_RiskBasedADL_claim2_above_threshold_equalized
-- name    : RiskBasedADL.claim2_above_threshold_equalized
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:26.229279+00:00
-- url     : https://prove2.me/theorems/28205442-e87c-5095-a06d-4ec7545c72ee
-- title:
--   Claim 2 (proof of Theorem 2.13) — accounts at or above the final maximal leverage end exactly at it
-- statement:
--   Let a mechanism satisfy Assumptions A.9–A.11 (with $p_\tau>0$). Fix $s\in S$ and $Q_1\in(0,\sum_iq_i)$, and let $t(Q_1)=\max_i\lambda_i(F_{Q_1}(s))$. If $\lambda_i(s)\ge t(Q_1)$, then $\lambda_i(F_{Q_1}(s))=t(Q_1)$.
--
--   Differences from the source:
--   - encoding: maxᵢ λᵢ(F_{Q₁}(s)) → ⨆ over Fin n; reason: Q₁ ∈ (0, ∑ qᵢ) forces n ≥ 1, so ⨆ is the maximum
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Claim 2 (proof of Theorem 2.13), p. 49

import Mathlib
import Definitions.hex_55.hex_7c.Def_RiskBasedADL_Mechanism

namespace RiskBasedADL

/-- **Claim 2 (proof of Theorem 2.13)** (arXiv:2603.15963v2, proof of Theorem 2.13, Claim 2, p. 49). Suppose an ADL
mechanism satisfies Assumptions A.9–A.11. Fix `s ∈ S`, `Q₁ ∈ (0, ∑ᵢ qᵢ)` and let
`t(Q₁) = maxᵢ λᵢ(F_{Q₁}(s))`. If `λᵢ(s) ≥ t(Q₁)`, then `λᵢ(F_{Q₁}(s)) = t(Q₁)`. -/
theorem claim2_above_threshold_equalized {n : ℕ} (pτ : ℝ) (hpτ : 0 < pτ) (F : Mechanism n) (h9 : AssumptionA9 F)
    (h10 : AssumptionA10 F) (h11 : AssumptionA11 pτ F)
    (s : State n) (Q₁ : ℝ) (hQ₁ : 0 < Q₁) (hQ₁' : Q₁ < s.totalQ) (i : Fin n)
    (hi : (F Q₁ s).maxLam pτ ≤ s.lam pτ i) :
    (F Q₁ s).lam pτ i = (F Q₁ s).maxLam pτ := by sorry

end RiskBasedADL
