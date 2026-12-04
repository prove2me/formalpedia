-- Prove2me | solution 1 for GlobalTheory.NormDescent.exists_of_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:42:36.560301+00:00
-- url     : https://prove2.me/submissions/6eba0589-627d-4cb2-9270-3c5fc1cf15c9

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatioDescendsDegenerationPsiFamily
import Definitions.hex_c8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdditivePointsDescendFieldExtension
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldTorsionPoints
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_90.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldNormalisedDegenerationData
import Theorems.hex_75.hex_da.Thm_GlobalTheory_ArcPull_fracMap_algebraMap
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_e2.hex_d8.Thm_GlobalTheory_DegPull_exists_isPullDeg
import Theorems.hex_05.hex_cd.Thm_GlobalTheory_FieldPull_exists_isPullDeg_cancel
import Theorems.hex_14.hex_fe.Thm_GlobalTheory_FieldPull_exists_isPullDeg_rescale
import Theorems.hex_ce.hex_bf.Thm_GlobalTheory_FieldPull_nonempty_psiOn_field
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormDescent
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.ArcPull GlobalTheory.TauTwist GlobalTheory.TorusExt
open GlobalTheory.PsiEvenPull (proj)
namespace GlobalTheory.NormDescent
theorem _root_.solution (hL : Laws) {k k₂ K : Type} [Field k] [Field k₂] [Field K] (i : k →+* k₂) (β₂ : k₂ →+* K)
    {β : k →+* K} (hi : β₂.comp i = β) (D : DegPre K) (ψ : PsiFam D) (hψ : ∀ χ, (ψ χ).IsGen) (D₀ : DegPre k)
    (h : IsPullDeg β D₀ (withPsi D ψ hψ)) (u : D.X → (FractionRing K)ˣ)
    (hu : ∀ χ (z : (TK K).left) J, Good D.P.L z J → val (D.psi χ) (𝟙 _) z J =
      unitAt (A := FractionRing K) (Z := (TK K).left) (𝟙 _) z (u χ) * val (ψ χ) (𝟙 _) z J)
    (a : D.X → k₂) (ha : ∀ χ, β₂ (a χ) = FractionRing.algEquiv K K (u χ).val) :
    ∃ (D₂ : DegPre k₂) (p : IsPullDeg β₂ D₂ D) (χ : D₂.P.A.left ⟶ D₀.P.A.left),
      IsPolFibre i D₀.P D₂.P χ ∧ proj p ≫ χ = proj h := by
  subst hi
  obtain ⟨D', h₁, -, hg⟩ := DegPull.exists_isPullDeg hL.polBaseChange k k₂ i D₀ ⊤ (FieldPull.nonempty_psiOn_field D₀)
    trivial
  obtain ⟨h₂, e₂⟩ := FieldPull.exists_isPullDeg_cancel k k₂ K i β₂ D₀ D' _ h₁ h
  have key : ∀ χ, fracMap β₂.injective (algebraMap k₂ (FractionRing k₂) (a χ)) = (u χ).val := fun χ => by
    rw [fracMap_algebraMap, ha]
    exact (FractionRing.algEquiv K K).injective ((FractionRing.algEquiv K K).commutes _)
  have hne : ∀ χ, algebraMap k₂ (FractionRing k₂) (a χ) ≠ 0 := fun χ e => (u χ).ne_zero (by
    rw [← key, e, map_zero])
  obtain ⟨q, hq⟩ : ∃ q : D'.X → (FractionRing k₂)ˣ,
      ∀ χ, Units.map (fracMap β₂.injective).toMonoidHom (q (h₂.xe χ)) = u χ :=
    ⟨fun y => Units.mk0 _ (hne (h₂.xe.symm y)), fun χ => Units.ext (by
      show fracMap β₂.injective (algebraMap k₂ (FractionRing k₂) (a (h₂.xe.symm (h₂.xe χ)))) = _
      rw [AddEquiv.symm_apply_apply, key])⟩
  obtain ⟨hD, hp⟩ := FieldPull.exists_isPullDeg_rescale β₂ D' D ψ hψ h₂ q fun χ z J hJ => by
    rw [hq]; exact hu χ z J hJ
  have f : IsPolFibre i D₀.P D'.P (proj h₁) := ⟨hg, pull_grp h₁, LBIso.symm ⟨h₁.w, h₁.w_gen⟩⟩
  refine ⟨rescale D' q, hD, proj (D := D₀) (D' := D') h₁, f, ?_⟩
  rw [hp]
  exact e₂
end GlobalTheory.NormDescent
