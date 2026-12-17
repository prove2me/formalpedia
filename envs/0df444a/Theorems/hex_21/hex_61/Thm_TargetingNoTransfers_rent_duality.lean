-- Prove2me | Theorems.hex_21.hex_61.Thm_TargetingNoTransfers_rent_duality
-- name    : TargetingNoTransfers.rent_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:44:38.40071+00:00
-- url     : https://prove2.me/theorems/2161d778-999b-5755-98d7-3380f1b5582f
-- title:
--   Strong duality for the rent objective
-- statement:
--   For primitives satisfying the standing assumptions and a market-clearing pure option mechanism, the inequality
--
--   $$\int_\Gamma U/\theta^*\,d\mu\le0$$
--
--   holds for every admissible indirect utility exactly when there exists a finite nonnegative dual certificate for the ratio constraints. This is the separation step that passes from the utility problem to the measure-valued dual.
-- source:
--   F. Tokarski, Targeting Without Transfers, https://arxiv.org/pdf/2602.00487v7, Appendix F.4, pp. 70–73, equations (52)–(53) and Definition 11.

import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace
open TargetingNoTransfers MeasureTheory

theorem TargetingNoTransfers.rent_duality {N : ℕ} (P : Primitives N) (hP : P.Standing) (q : Pt N) (x : Pt N → Pt N)
    (hx : IsPureOptionMech P.G P.s q x) :
    (∀ U : Pt N → ℝ, InUcal U → sint (rentMeasure P q) (fun θ => U θ / thetaStar q θ) ≤ 0) ↔
    ∃ γ : Fin N → Measure (Pt N × Pt N), IsDualCertificate P q γ := by sorry
