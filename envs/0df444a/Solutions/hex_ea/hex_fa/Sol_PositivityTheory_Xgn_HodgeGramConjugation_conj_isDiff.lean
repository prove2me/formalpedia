-- Prove2me | solution 1 for PositivityTheory.Xgn.HodgeGramConjugation.conj_isDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:06:15.652152+00:00
-- url     : https://prove2.me/submissions/deca13b4-a465-4ecb-a844-85d204f64f70

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_03.hex_38.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HodgeGramComplexConjugate
import Theorems.hex_7a.hex_a7.Thm_PositivityTheory_Xgn_HodgeGramConjugation_dj_dj
import Theorems.hex_45.hex_16.Thm_PositivityTheory_Xgn_HodgeGramConjugation_fderiv_star_star
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HodgeGramConjugation
open scoped CategoryTheory.Obj
variable {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A'] {φ : A'.left ⟶ A.left} [IsIso φ]
namespace PositivityTheory.Xgn.HodgeGramConjugation
theorem _root_.solution (h : IsGrpPullback A' A cj φ) {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
    {w : Fin g → ℂ} {v : epsR ℂ ⟶ A} (H : u.IsDiff w v) : (conjUnif h u).IsDiff (star w) (twVec h v) := by
  intro U hU f
  have hU' : ⊤ ≤ (v.left ≫ inv φ) ⁻¹ᵁ U := (top_le_invol dj_dj (v.left ≫ inv φ) U).1 hU
  have e := H (inv φ ⁻¹ᵁ U) hU' (((inv φ).appLE U _ le_rfl).hom f)
  have e₁ := val_spMap (dualMap (starRingEnd ℂ)) (v.left ≫ inv φ) U hU' hU f
  have e₂ := appLE_comp v.left (inv φ) U _ le_rfl hU' hU' f
  have e₃ : (fun z => valAt' ((conjUnif h u).ex z).left U f) =
      fun z => star (valAt' (u.ex (star z)).left (inv φ ⁻¹ᵁ U) (((inv φ).appLE U _ le_rfl).hom f)) :=
    funext fun z => valAt'_tw h _ U f
  rw [e₃]
  refine Eq.trans ?_ ((congrArg star e).trans (fderiv_star_star _ w).symm)
  refine (congrArg TrivSqZeroExt.snd e₁).trans ?_
  rw [e₂]
  simp [dualMap]
end PositivityTheory.Xgn.HodgeGramConjugation
