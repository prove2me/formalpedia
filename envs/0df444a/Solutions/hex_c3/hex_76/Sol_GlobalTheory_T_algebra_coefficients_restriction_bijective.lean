-- Prove2me | solution 1 for GlobalTheory.T.algebra_coefficients_restriction_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:19:05.91383+00:00
-- url     : https://prove2.me/submissions/eea70b2b-c1eb-4a75-9d16-5d4466a04c2c

import Mathlib
import Definitions.hex_70.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraCoefficientsRestrictionBijective
import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_85.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraCoefficientsRestrictionBijectiveStatement
import Theorems.hex_83.hex_8c.Thm_GlobalTheory_CxCoh_single_algebra_restriction_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh GlobalTheory.CatCoh
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (C C' : Type 1) [Category.{0} C] [Category.{0} C'] (F : C ⥤ CommAlgCat.{0} R) (G : C' ⥤ C), Function.Bijective (CoefMap.restrict F G).pull1 → Function.Bijective (CoefMap.restrict F G).pull2 → ((Cx.single (Coef.ofAlg F)).resMap G).PullbackBijectiveDegreesOneTwo := by
  first | exact @GlobalTheory.CxCoh.single_algebra_restriction_bijective | exact GlobalTheory.CxCoh.single_algebra_restriction_bijective | (intros; apply GlobalTheory.CxCoh.single_algebra_restriction_bijective <;> assumption)
end _root_.GlobalTheory.T
