-- Prove2me | solution 1 for PositivityTheory.Xgn.DegreeMultiplicationNorm.exists_eff_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:21:25.639547+00:00
-- url     : https://prove2.me/submissions/5b425ac5-a2a5-442f-b422-b171354f05b1

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVariety
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_5e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHighTwistSectionNeZeroStatement
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_95.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPositiveDefiniteQuadraticFormEndomorphisms
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_e0.hex_d2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_DegreeMultiplicationNorm
import Theorems.hex_b8.hex_5d.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_cls_tw
import Theorems.hex_df.hex_34.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_eff_of_sec
import Theorems.hex_39.hex_96.Thm_GlobalTheory_AbLaw_isLB_tw
import Theorems.hex_09.hex_bd.Thm_GlobalTheory_T_exists_high_twist_section_ne_zero
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.DegreeMultiplicationNorm
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU
open GlobalTheory.FiniteCover GlobalTheory.CechPic
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {X : Scheme.{0}}
namespace PositivityTheory.Xgn.DegreeMultiplicationNorm
theorem _root_.solution [IsIntegral X] {R : Type} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) {H : LB X}
    (hH : H.IsLB) {m : ℕ} {s : Fin (m + 1) → LB.Sec H} (hs : VeryAmpleBy f H s) (c : Pic X) :
    ∃ N : ℕ, Eff (N • cls H hH - c) := by
  obtain ⟨M, hM, e⟩ := cls_surj (-c)
  obtain ⟨t₀, ht⟩ := GlobalTheory.T.exists_high_twist_section_ne_zero R X f H m s M hH hM hs
  obtain ⟨σ, i, hσ⟩ := ht (t₀.toNat : ℕ) (Int.self_le_toNat t₀)
  have := eff_of_sec (isLB_tw hM hH _) σ i hσ
  rw [cls_tw hM hH, e, natCast_zsmul] at this
  exact ⟨t₀.toNat, by rwa [sub_eq_neg_add]⟩
end PositivityTheory.Xgn.DegreeMultiplicationNorm
