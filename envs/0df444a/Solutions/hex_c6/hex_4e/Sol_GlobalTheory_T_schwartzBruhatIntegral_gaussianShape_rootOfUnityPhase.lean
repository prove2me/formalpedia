-- Prove2me | solution 1 for GlobalTheory.T.schwartzBruhatIntegral_gaussianShape_rootOfUnityPhase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T21:57:07.652236+00:00
-- url     : https://prove2.me/submissions/161ebc1c-7d42-43ec-976f-7b60f4666551

import Mathlib
import Definitions.hex_1e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatIntegralGaussianShapeRootOfUnityPh
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_7b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatIntegralGaussianShapeRootOfUnityPhStatement
import Theorems.hex_0f.hex_d1.Thm_GlobalTheory_Phase_ph_haar_of_shape


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex GlobalTheory.SW GlobalTheory.Phase
open scoped ComplexConjugate Real
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (κ ι : Type) [Fintype κ] [Fintype ι] [DecidableEq ι], ∀ φ : Matrix κ ι ℚ → ℂ, Shape φ → Ph (haar φ) := by
  first | exact @GlobalTheory.Phase.ph_haar_of_shape | exact GlobalTheory.Phase.ph_haar_of_shape | (intros; apply GlobalTheory.Phase.ph_haar_of_shape <;> assumption)
end _root_.GlobalTheory.T
