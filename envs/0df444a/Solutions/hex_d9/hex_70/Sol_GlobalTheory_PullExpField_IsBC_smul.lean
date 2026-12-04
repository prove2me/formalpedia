-- Prove2me | solution 1 for GlobalTheory.PullExpField.IsBC.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:32:27.783302+00:00
-- url     : https://prove2.me/submissions/19d14fdf-9ba5-47f3-bc10-8694b2f179f8

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_85.hex_08.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionCommutesPullbackCmEndoFourLeStatement
import Definitions.hex_f3.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionPullbackSourceLevelOneStatement
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegralStatement
import Definitions.hex_3e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralExpansionUniqueOfUniformizationStatement
import Definitions.hex_0b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralDegenerationFamilyBaseChangeExtensionFieStatement
import Definitions.hex_6c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PullAlExtensionFieldOfFractionStatement
import Definitions.hex_fa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PullAlLinearCombinationStatement
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Theorems.hex_17.hex_8d.Thm_GlobalTheory_PullExpField_sval_secScale
import Theorems.hex_74.hex_fe.Thm_GlobalTheory_PullExpField_hom_BF
import Theorems.hex_cc.hex_e6.Thm_GlobalTheory_PullExpField_sval_smul
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_69.hex_e4.Thm_GlobalTheory_ExpInt_secScal_sval
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal
import Theorems.hex_9e.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_of_sval
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_05.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sval_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.PullExpField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange
variable {V : Type} [CommRing V] [IsDomain V]
variable (D : DegPre V) (F : Type) [Field F] [Algebra (FractionRing V) F]
variable {D F} {k : ℕ}
namespace GlobalTheory.PullExpField
namespace IsBC
theorem _root_.solution {θ : Fam D F k} {g : ∀ α : D.X, D.SecB k α} (h : IsBC D F θ g) (t : V) :
    IsBC D F (toF V F t • θ) (fun α => SecOps.secScale (scal D.P.A.hom t) (g α)) := fun α =>
  SectionScalarValuation.secScal_of_sval D.P.isLB fun y J hJ => by
    rw [sval_secScale _ _ _ _ hJ, sval_smul _ _ _ _ _ hJ, SectionScalarValuation.secScal_sval (h α) _ _ hJ, gs_scal,
      Category.assoc, Over.w, hom_BF, ← Category.assoc, constVal_specMap]
end IsBC
end GlobalTheory.PullExpField
