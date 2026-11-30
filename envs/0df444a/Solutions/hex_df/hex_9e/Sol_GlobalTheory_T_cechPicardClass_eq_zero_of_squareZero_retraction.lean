-- Prove2me | solution 1 for GlobalTheory.T.cechPicardClass_eq_zero_of_squareZero_retraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:00.273579+00:00
-- url     : https://prove2.me/submissions/876d54ba-6bf4-41ab-b6b6-6054864ad879

import Mathlib
import Definitions.hex_ab.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardClassEqZeroOfSquareZeroRetraction
import Mathlib
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfSmallExtension
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardClassEqZeroOfSquareZeroRetractionStatement
import Theorems.hex_3a.hex_40.Thm_GlobalTheory_CechPic_eq_zero_of_sqZero_retract


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X X' : Scheme.{0}} (i : X ⟶ X') (q : X' ⟶ X), i ≫ q = 𝟙 X → (∀ x, i (q x) = x) → IsUnit (2 : Γ(X', ⊤)) → (∀ (W : X'.Opens) (f g : Γ(X', W)), (i.app W).hom f = 0 → (i.app W).hom g = 0 → f * g = 0) → ∀ (c : GlobalTheory.CechPic.Pic X'), GlobalTheory.CechPic.pull i c = 0 → 2 • c = 0 → c = 0 := by
  first | exact @GlobalTheory.CechPic.eq_zero_of_sqZero_retract | exact GlobalTheory.CechPic.eq_zero_of_sqZero_retract | (intros; apply GlobalTheory.CechPic.eq_zero_of_sqZero_retract <;> assumption)
end _root_.GlobalTheory.T
