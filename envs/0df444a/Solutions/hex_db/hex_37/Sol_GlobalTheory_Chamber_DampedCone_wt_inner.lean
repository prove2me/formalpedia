-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.wt_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:23:21.040483+00:00
-- url     : https://prove2.me/submissions/1d61bbd8-47f2-46e7-802d-09bf11482922

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_b0.hex_60.Thm_GlobalTheory_Chamber_DampedCone_sub_pr_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution {P : Finset (SV k)} (u : SV k) {y : A0 k} (hy : y ∈ aP P) : ⟪wt P u, y⟫_ℝ = 0 := sub_pr_inner _ hy
end GlobalTheory.Chamber.DampedCone
