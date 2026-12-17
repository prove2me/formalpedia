-- Prove2me | solution 1 for GlobalTheory.T.isogeny_comp_and_degree_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:33:41.934754+00:00
-- url     : https://prove2.me/submissions/cef81d4a-0eec-4578-8b2d-b51d32e2c2fa

import Mathlib
import Definitions.hex_63.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyCompAndDegreeMul
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_85.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyCompAndDegreeMulStatement
import Theorems.hex_6c.hex_67.Thm_GlobalTheory_AV_AbVar_isIsogeny_comp_and_deg_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (A B C : AbVar K) (f : A ⟶ B) (g : B ⟶ C), IsIsogeny f → IsIsogeny g → IsIsogeny (f ≫ g) ∧ deg (f ≫ g) = deg f * deg g := by
  first | exact @GlobalTheory.AV.AbVar.isIsogeny_comp_and_deg_comp | exact GlobalTheory.AV.AbVar.isIsogeny_comp_and_deg_comp | (intros; apply GlobalTheory.AV.AbVar.isIsogeny_comp_and_deg_comp <;> assumption)
end _root_.GlobalTheory.T
