-- Prove2me | solution 2 for GlobalTheory.LevelPullIso.exists_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:55:09.526059+00:00
-- url     : https://prove2.me/submissions/b7b112e8-3eea-499c-a1ff-c1b9cebeea8b

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_2a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelThetaPtOfPolarisedIso
import Theorems.hex_13.hex_04.Thm_GlobalTheory_LevelPullIso_basis_pow
import Theorems.hex_57.hex_1f.Thm_GlobalTheory_LevelPullIso_basis_indep
import Theorems.hex_73.hex_7b.Thm_GlobalTheory_LevelPullIso_basis_span
import Theorems.hex_99.hex_65.Thm_GlobalTheory_LevelPullIso_basis_pairing
import Theorems.hex_37.hex_c0.Thm_GlobalTheory_LevelPullIso_comp_pow_eq_one_iff
import Theorems.hex_bd.hex_4f.Thm_GlobalTheory_ThetaPtDet_linComb_comp
import Theorems.hex_9e.hex_ce.Thm_GlobalTheory_weilIs_iso_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LevelPullIso
open ReciprocityTheory.ChartRestriction.G.Out
namespace GlobalTheory.LevelPullIso
theorem _root_.solution (hL : Laws) {S : Scheme.{0}} [IsLocallyNoetherian S] {P P' : PolAV S} (hg' : P'.g = P.g)
    (φ : P.A ≅ P'.A) [IsMonHom φ.hom] (hw : LBIso P.L (P'.L.pull φ.hom.left)) {M : ℕ} {ze : Γ(S, ⊤)ˣ}
    (lev' : Level P' M ze) : ∃ lev : Level P M ze, ∀ i, lev.pt i ≫ φ.hom = levelBasis lev' hg' i := by
  obtain ⟨w, hw⟩ := hw
  obtain ⟨x, hx⟩ : ∃ x : Fin (2 * P.g) → (baseOver S ⟶ P.A), ∀ i, x i ≫ φ.hom = levelBasis lev' hg' i :=
    ⟨fun i => levelBasis lev' hg' i ≫ φ.inv, fun i => by simp⟩
  have ht : ∀ i, x i ^ M = 1 := fun i => by
    rw [← comp_pow_eq_one_iff φ, hx]; exact basis_pow lev' hg' i
  have hc : ∀ {T : Over S} (h : T ⟶ baseOver S) (a : Fin (2 * P.g) → ℕ),
      linComb (fun i => h ≫ x i) a ≫ φ.hom = linComb (fun i => h ≫ levelBasis lev' hg' i) a := fun h a => by
    rw [ThetaPtDet.linComb_comp]
    exact congrArg (linComb · a) (funext fun i => by rw [Category.assoc, hx])
  refine ⟨⟨x, lev'.prim, ht, fun K _ _ s c c' e => ?_, fun K _ _ s y hy => ?_, fun i j => ?_⟩, hx⟩
  · exact basis_indep lev' hg' K s c c' ((hc _ _).symm.trans ((congrArg (· ≫ φ.hom) e).trans (hc _ _)))
  · obtain ⟨c, e⟩ := basis_span lev' hg' K s (y ≫ φ.hom) ((comp_pow_eq_one_iff φ y M).2 hy)
    exact ⟨c, (cancel_mono φ.hom).1 ((hc _ _).trans e)⟩
  · rw [← weilIs_iso_iff hL.globalFns hL.cube P P' φ w hw M _ _ (ht i) (ht j), hx, hx]
    exact basis_pairing lev' hg' i j
end GlobalTheory.LevelPullIso
