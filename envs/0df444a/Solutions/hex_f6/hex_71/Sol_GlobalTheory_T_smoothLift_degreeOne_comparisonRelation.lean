-- Prove2me | solution 1 for GlobalTheory.T.smoothLift_degreeOne_comparisonRelation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:57:43.930953+00:00
-- url     : https://prove2.me/submissions/3ff541bd-01b9-415a-ae52-5950948d01c4

import Mathlib
import Definitions.hex_63.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothLiftDegreeOneComparisonRelation
import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_2f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothLiftDegreeOneComparisonRelationStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_9f.hex_73.Thm_GlobalTheory_PDForm_CrysCmp_lift_rel1_pull1_cmp1
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Data) (Λ : Lift D) (m : IsMor (dp0 D.R) D.s D.κ D.t (RingHom.id D.R) D.i) (c : FirstDeRham D.s), Λ.Rel1 (m.pull1 c) (cmp1 D.s c) := by
  first | exact @GlobalTheory.PDForm.CrysCmp.lift_rel1_pull1_cmp1 | exact GlobalTheory.PDForm.CrysCmp.lift_rel1_pull1_cmp1 | (intros; apply GlobalTheory.PDForm.CrysCmp.lift_rel1_pull1_cmp1 <;> assumption)
end _root_.GlobalTheory.T
