-- Prove2me | solution 1 for GlobalTheory.ZJ.Core.nonempty_law_of_hasTests_of_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:34:05.336341+00:00
-- url     : https://prove2.me/submissions/5fbf65c5-98a1-4481-b3a7-c5ef3557fabf

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibreEqSpecialFibreOfReductionIndepStatement
import Definitions.hex_76.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmoothOfRelativeDimensionGroupSchemeOfTestsStatement
import Definitions.hex_78.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestCartOfSpecialFibreSurjectiveStatement
import Definitions.hex_bd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibreLawOfTestCartesianStatement
import Definitions.hex_0e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtensionStatement
import Definitions.hex_82.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInverseExtensionProperClosureStatement
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLawAbelianSchemeProperClosureStatement
import Definitions.hex_40.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLawOfHasTestsOfIndep
import Theorems.hex_58.hex_b3.Thm_GlobalTheory_T_exists_inverse_extension_properClosure
import Theorems.hex_b4.hex_18.Thm_GlobalTheory_T_exists_mul_of_isSquare_of_fibLaw
import Theorems.hex_31.hex_ad.Thm_GlobalTheory_T_fibreLaw_of_testCartesian
import Theorems.hex_63.hex_30.Thm_GlobalTheory_T_fibre_eq_specialFibre_of_reduction_indep
import Theorems.hex_7b.hex_9a.Thm_GlobalTheory_T_nonempty_law_abelianSchemeProperClosure
import Theorems.hex_4b.hex_2d.Thm_GlobalTheory_T_smoothOfRelativeDimension_groupScheme_of_tests
import Theorems.hex_4e.hex_50.Thm_GlobalTheory_T_testCart_of_specialFibre_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ
namespace GlobalTheory.ZJ
namespace Core
theorem _root_.solution :
    ∀ C : Core, C.HasTests → C.Indep → Nonempty C.Law := by
  intro C hT hI
  have hF : C.Fib := GlobalTheory.T.fibre_eq_specialFibre_of_reduction_indep C hI
  have hS := GlobalTheory.T.smoothOfRelativeDimension_groupScheme_of_tests C hT hF
  have hC : C.TestCart := GlobalTheory.T.testCart_of_specialFibre_surjective C hF hS
  have hL : C.FibLaw := GlobalTheory.T.fibreLaw_of_testCartesian C hC
  exact GlobalTheory.T.nonempty_law_abelianSchemeProperClosure C hS hC (GlobalTheory.T.exists_mul_of_isSquare_of_fibLaw C hT hS hC hL) (GlobalTheory.T.exists_inverse_extension_properClosure C hT hS hC hL)
end Core
end GlobalTheory.ZJ
