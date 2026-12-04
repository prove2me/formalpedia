-- Prove2me | solution 1 for GlobalTheory.EndPullNu.iotaK_endK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:41:07.737579+00:00
-- url     : https://prove2.me/submissions/4b1ba04b-3096-42fe-8d0a-e6a96d67a412

import Mathlib
import Definitions.hex_51.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NuChain
import Definitions.hex_7b.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_NuChainPf
import Definitions.hex_db.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtDone
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_52.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_Imports
import Definitions.hex_18.hex_19.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PullbackValuationNormPel
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntOfVgeZero
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueLiftSpecOfIsLocalizationAway
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_a9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPullByEndOfPullRel
import Theorems.hex_28.hex_fc.Thm_GlobalTheory_EndPullNu_iotaK_fst
import Theorems.hex_fa.hex_64.Thm_GlobalTheory_EndPullNu_iotaK_snd
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_65.hex_5c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DiagonalPowerBalanced_PowTauBalanced_act
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.PullbackSections IsLocalRing
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndPullNu
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {t : SAB H (Sp V)} {tK : SAB H (Sp (FractionRing V))} (m : SABMap tK t (Out.jK V))
namespace GlobalTheory.EndPullNu
theorem _root_.solution (π : 𝓞 E) : iotaK m ≫ endK (t.act.act π) = (tK.act.act π).left ≫ iotaK m := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, iotaK_fst, m.act, endK, pullback.lift_fst, ← Category.assoc, iotaK_fst]
  · rw [Category.assoc, Category.assoc, iotaK_snd, Over.w, endK, pullback.lift_snd, ← Category.assoc, iotaK_snd,
      Category.comp_id]
end GlobalTheory.EndPullNu
