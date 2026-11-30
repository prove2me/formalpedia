-- Prove2me | solution 1 for PositivityTheory.Xgn.height_bound_complex_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:23:57.283287+00:00
-- url     : https://prove2.me/submissions/945f5401-d0cb-4eee-868c-36a1c6c1f904

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_6a.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartBaseChangeStatement
import Definitions.hex_c8.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackUniqueStatement
import Definitions.hex_17.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugateStatement
import Definitions.hex_f2.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IsPrincipalIffOfBaseChange
import Definitions.hex_59.hex_98.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HeightBoundComplexConjugate
import Theorems.hex_9b.hex_9b.Thm_PositivityTheory_Xgn_QuotientUniformizationConjugate_exists_bc
import Theorems.hex_a1.hex_b6.Thm_PositivityTheory_Xgn_QuotientUniformizationConjugate_exists_lift
import Theorems.hex_7c.hex_01.Thm_PositivityTheory_Xgn_QuotientUniformizationConjugate_hodge_congr
import Theorems.hex_91.hex_92.Thm_CoverDenseAlt_isPrincipal_iff_of_base_change
import Theorems.hex_d6.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeForm_conj
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_conj
import Theorems.hex_6f.hex_e6.Thm_GlobalTheory_T_abelian_part_base_change
import Theorems.hex_91.hex_99.Thm_GlobalTheory_T_hodge_inner_product_conjugate
import Theorems.hex_cc.hex_f8.Thm_GlobalTheory_T_hodge_inner_product_pullback_unique
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
open PositivityTheory.Xgn.QuotientUniformizationConjugate
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X : Scheme.{0}) (t : SAB H X) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel t.G ξ Li) (K : Type) (J : K → Type) (y : (Σ k, J k) → Ω) (h : LieMetric M y) (C : ℝ) (z : Sp ℂ ⟶ X), AbBound t h C (spMap (starRingEnd ℂ) ≫ z) → AbBound t h C z := by
  intro E _ _ _ H X t Ω _ ξ Li _ _ M K J y h C z hb P
  obtain ⟨P', mK, mB, c1, c2⟩ := GlobalTheory.T.abelian_part_base_change E H X t ℂ ℂ z P (starRingEnd ℂ)
  obtain ⟨hp, hb'⟩ := hb P'
  refine ⟨(CoverDenseAlt.isPrincipal_iff_of_base_change E H ℂ ℂ (starRingEnd ℂ) P.tB P'.tB mB).1 hp, fun v v₀ c hv hv₀ hc => ?_⟩
  have hid : 𝟙 (Sp ℂ) ≫ spMap (starRingEnd ℂ) = spMap (starRingEnd ℂ) ≫ 𝟙 (Sp ℂ) := by
    rw [Category.id_comp, Category.comp_id]
  obtain ⟨u, hu, hut⟩ := exists_bc (starRingEnd ℂ) (𝟙 (Sp ℂ)) _ hid v
  obtain ⟨v', hv', hvt⟩ := exists_lift mK.cart (𝟙 (Sp ℂ)) u
  obtain ⟨v₀', hv₀', -⟩ := exists_bc (starRingEnd ℂ) z _ rfl v₀
  obtain ⟨a, ha, -⟩ := exists_bc (starRingEnd ℂ) (𝟙 (Sp ℂ)) _ rfl (v ≫ P.τ.q ≫ P.e.hom)
  obtain ⟨b, hb₁, -⟩ := exists_bc (starRingEnd ℂ) (𝟙 (Sp ℂ)) _ hid (v ≫ P.τ.q ≫ P.e.hom)
  have hv'' : lf v' ≫ mK.φ = spMap (dualMap (starRingEnd ℂ)) ≫ lf v := hv'.trans hu
  have hv₀'' : lf v ≫ P.m.φ = lf v₀ := hv₀
  have e₁ : lf v' ≫ P'.m.φ = lf v₀' := by
    rw [← c1, ← Category.assoc, hv'', Category.assoc, hv₀'', hv₀']
  have e₂ : lf (v' ≫ P'.τ.q ≫ P'.e.hom) ≫ mB.φ = lf b := by
    have s₁ : lf (v' ≫ P'.τ.q ≫ P'.e.hom) = lf v' ≫ (P'.τ.q ≫ P'.e.hom).left := rfl
    have s₂ : lf (v ≫ P.τ.q ≫ P.e.hom) = lf v ≫ (P.τ.q ≫ P.e.hom).left := rfl
    rw [hb₁, s₁, s₂, Category.assoc, ← c2, ← Category.assoc, hv'', Category.assoc]
  have h₁ := GlobalTheory.T.hodge_inner_product_conjugate E H (Sp ℂ) P.tB (𝟙 _) _ _ a a c ha ha hc
  have hab : lf a = lf b := ha.trans hb₁.symm
  have h₂ := hodge_congr P.tB.PP.L hid.symm hab hab h₁
  have h₃ := ((GlobalTheory.T.hodge_inner_product_pullback_unique E H (Sp ℂ) (Sp ℂ) P'.tB P.tB (spMap (starRingEnd ℂ)) mB (𝟙 _) _ _ b b e₂ e₂).1 _).2 h₂
  have h₄ := hb' v' v₀' _ (hvt (hut hv)) e₁ h₃
  rw [h.conj z v₀ v₀ v₀' v₀' hv₀' hv₀', Complex.conj_re, Complex.conj_re] at h₄
  exact h₄
end PositivityTheory.Xgn
