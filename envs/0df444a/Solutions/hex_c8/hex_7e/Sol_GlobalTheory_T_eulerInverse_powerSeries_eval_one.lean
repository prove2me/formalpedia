-- Prove2me | solution 1 for GlobalTheory.T.eulerInverse_powerSeries_eval_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:20:20.184635+00:00
-- url     : https://prove2.me/submissions/ae598871-59c2-4717-82b1-529735bfd41a

import Mathlib
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerInversePowerSeriesEvalOne
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_94.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerInversePowerSeriesEvalOneStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] (c : ℕ → ℂ), (Summable fun d => ‖c d‖) → ∀ (Q : ι → ℂ),
    PowerSeries.mk c * ∏ p, (1 - PowerSeries.C (Q p) * PowerSeries.X) = 1 →
    (∏ p, (1 - Q p)) ≠ 0 ∧ HasSum c (∏ p, (1 - Q p))⁻¹ := by
  first | exact @GlobalTheory.JSW.eulerInverse_eval_one | exact GlobalTheory.JSW.eulerInverse_eval_one | (intros; apply GlobalTheory.JSW.eulerInverse_eval_one <;> assumption)
end _root_.GlobalTheory.T
