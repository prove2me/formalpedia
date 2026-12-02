-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.gaga_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:09:03.430735+00:00
-- url     : https://prove2.me/submissions/706560f0-39a2-4b9b-828e-e80ef0c0bba5

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorComplexStatement
import Definitions.hex_52.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompareStatement
import Definitions.hex_f9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeBasisPullbackDominantStatement
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_db.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorEmbedding
import Theorems.hex_31.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_val_eq
import Theorems.hex_fc.hex_e7.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_val_mul__4298aa8cd9f6
import Theorems.hex_06.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_val_pull
import Theorems.hex_39.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_val_const
import Theorems.hex_08.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_mem_genFibre
import Theorems.hex_b3.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_reg_of_two_gens
import Theorems.hex_85.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_centre_mem
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_spMap_id
import Theorems.hex_f3.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_extends_pull
import Theorems.hex_91.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_cpt_base_change
import Theorems.hex_bf.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_constClosed_complex
import Theorems.hex_41.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_val_pull
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_8d.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_pull_reg_and_gen
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_d6.hex_88.Thm_GlobalTheory_T_gaga_line_generator_complex
import Theorems.hex_39.hex_cc.Thm_GlobalTheory_T_lattice_basis_pullback_dominant
import Theorems.hex_0c.hex_d4.Thm_GlobalTheory_T_proper_model_generic_fibre_compare
import Theorems.hex_05.hex_64.Thm_GlobalTheory_top_le_preimage_comp
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open TensorProduct
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GagaRat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : GagaSections → ∀ (K : Type) [Field K] (σ : K →+* ℂ) (X : Scheme.{0}) (s : X ⟶ Sp K) (Ω : Type) [Field Ω] [Algebra K Ω] (ξ : Sp Ω ⟶ X) (L : Lat ξ Ω) (W : X.Opens) (F : (Sp ℂ ⟶ X) → ℂ), IsProper s → Smooth s → ξ ≫ s = spMap (algebraMap K Ω) → IsCptGen ξ → ConstClosed K Ω → L.IsVB 1 ⊤ → genPt ξ ∈ W → (∀ p : Cpt ξ, p.1 ∈ W → L.IsGenAt p 1) → (∀ (x : Sp ℂ ⟶ X) (h : genPt ξ ⤳ centre x), x ≫ s = spMap σ → ∃ t : Ω, L.IsGenAt ⟨centre x, h⟩ t ∧ ExtendsUnitAt s σ ξ W F t x) → ∃ (f : Ω) (κ : ℂ), κ ≠ 0 ∧ (∀ p : Cpt ξ, L.IsGenAt p f) ∧ ∀ y : Sp ℂ ⟶ X, y ≫ s = spMap σ → ⊤ ≤ y ⁻¹ᵁ W → genPt ξ ⤳ centre y → ValAt ξ y f (κ * F y) := by
  intro hG K _ σ X s Ω _ _ ξ L W F hP hS hξs hξ hCC hVB hW hW1 hext
  haveI : CharZero K := σ.charZero
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨Ω', _, _, i, ξ', h1, hD, hξ', hsp⟩ := cpt_base_change K σ X s Ω ξ hξs hξ hCC
  have hc : pullback.fst s (spMap σ) ≫ s = pullback.snd s (spMap σ) ≫ spMap σ := pullback.condition
  generalize hf : pullback.fst s (spMap σ) = f at *
  generalize hs' : pullback.snd s (spMap σ) = s' at *
  have hpb : IsPullback f s' s (spMap σ) := by
    rw [← hf, ← hs']; exact IsPullback.of_hasPullback s (spMap σ)
  have hP' : IsProper s' := MorphismProperty.of_isPullback hpb hP
  have hS' : Smooth s' := MorphismProperty.of_isPullback hpb hS
  have hVB' : (L.pull ξ' f i.toAddMonoidHom).IsVB 1 ⊤ := by
    intro p' _
    obtain ⟨U, hU, b, hb, hq⟩ := hVB ⟨f p'.1, hD.specializes p'⟩ trivial
    have hb0 : b 0 ≠ 0 := (hq ⟨f p'.1, hD.specializes p'⟩ trivial hU).1.ne_zero 0
    have hib : i (b 0) ≠ 0 := (map_ne_zero i).2 hb0
    refine ⟨f ⁻¹ᵁ U, hU, fun k => i (b k), ?_, fun q' _ hq' => ?_⟩
    · rw [Set.range_unique]
      refine eq_top_iff.2 fun z _ => Submodule.mem_span_singleton.2 ⟨z / i (b default), ?_⟩
      exact div_mul_cancel₀ z hib
    · exact GlobalTheory.T.lattice_basis_pullback_dominant X Ω ξ _ Ω' ξ' f i Ω Ω' i.toAddMonoidHom hD
        (fun a e => by simp) L 1 b q' (hD.specializes q')
        (LinearIndependent.of_subsingleton 0 hib) (hq ⟨f q'.1, hD.specializes q'⟩ trivial hq')
  have hW' : genPt ξ' ∈ f ⁻¹ᵁ W := by
    show f (genPt ξ') ∈ W
    rw [hD.map_genPt]; exact hW
  have hW1' : ∀ p' : Cpt ξ', p'.1 ∈ f ⁻¹ᵁ W → (L.pull ξ' f i.toAddMonoidHom).IsGenAt p' 1 := fun p' hp' => by
    obtain ⟨h, -, hg⟩ := pull_reg_and_gen X Ω ξ _ Ω' ξ' f i hD p'
    simpa using hg L 1 (hW1 ⟨f p'.1, h⟩ hp')
  have hext' : ∀ (x : Sp ℂ ⟶ _) (h : genPt ξ' ⤳ centre x), x ≫ s' = spMap (RingHom.id ℂ) →
      ∃ t : Ω', (L.pull ξ' f i.toAddMonoidHom).IsGenAt ⟨centre x, h⟩ t ∧
        ExtendsUnitAt s' (RingHom.id ℂ) ξ' (f ⁻¹ᵁ W) (fun y => F (y ≫ f)) t x := by
    intro x h hx
    have hxs : (x ≫ f) ≫ s = spMap σ := by
      rw [Category.assoc, hc, ← Category.assoc, hx, spMap_id, Category.id_comp]
    have hcx : genPt ξ ⤳ centre (x ≫ f) := hD.specializes ⟨centre x, h⟩
    obtain ⟨t, ht, hE⟩ := hext (x ≫ f) hcx hxs
    obtain ⟨h2, -, hg⟩ := pull_reg_and_gen X Ω ξ _ Ω' ξ' f i hD ⟨centre x, h⟩
    exact ⟨i t, hg L t ht, extends_pull hc hD hξ' hVB hW1 x hcx ht hE⟩
  obtain ⟨f', κ, hκ, hgen, hval⟩ := GlobalTheory.T.gaga_line_generator_complex hG _ s' Ω' ξ' (L.pull ξ' f i.toAddMonoidHom) (f ⁻¹ᵁ W)
    (fun y => F (y ≫ f)) hP' hS' h1 hξ' (constClosed_complex Ω') hVB' hW' hW1' hext'
  letI : Algebra K ℂ := σ.toAlgebra
  haveI : IsProper s := hP
  obtain ⟨t, c, hgt, hft⟩ := GlobalTheory.T.proper_model_generic_fibre_compare X Ω ξ K s _ Ω' ξ' f i ℂ s' hξs (algebraMap K Ω).injective
    (algebraMap K ℂ).injective hpb h1 hD hξ hξ' hCC L f'
    (fun p _ => by
      obtain ⟨U, hU, b, hb, hq⟩ := hVB p trivial
      exact ⟨U, hU, b, hb, fun q _ hqU => hq q trivial hqU⟩) hgen
  have hgt' : ∀ p : Cpt ξ, L.IsGenAt p t := fun p => hgt p (mem_genFibre s hξs p)
  have hf0 : f' ≠ 0 := (hgen ⟨genPt ξ', specializes_rfl⟩).1
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hf0 (by rw [hft]; simp)
  refine ⟨t, κ / c, div_ne_zero hκ hc0, hgt', fun y hy hyW hyc => ?_⟩
  have hlift : y ≫ s = 𝟙 _ ≫ spMap σ := by rw [hy, Category.id_comp]
  obtain ⟨y', hy'f, hy's⟩ : ∃ y' : Sp ℂ ⟶ _, y' ≫ f = y ∧ y' ≫ s' = 𝟙 _ :=
    ⟨hpb.lift y (𝟙 _) hlift, hpb.lift_fst _ _ _, hpb.lift_snd _ _ _⟩
  subst hy'f
  have hc' : genPt ξ' ⤳ centre y' := hsp _ hyc
  have hys' : y' ≫ s' = spMap (RingHom.id ℂ) := by rw [hy's, spMap_id]
  have hv1 := hval y' hys' ((GlobalTheory.top_le_preimage_comp _ _ _).1 hyW) hc'
  obtain ⟨s₀, hs₀⟩ := reg_of_two_gens (hW1 ⟨centre (y' ≫ f), hyc⟩ (centre_mem hyW)) (hgt' ⟨centre (y' ≫ f), hyc⟩)
  have hv : ValAt ξ (y' ≫ f) t ((Scheme.stalkClosedPointTo (y' ≫ f)).hom s₀) := ⟨hyc, s₀, hs₀, rfl⟩
  have hv' := val_pull hD y' hc' hv
  have hcv := val_const s' h1 (RingHom.id ℂ) y' hys' hc' c
  have hm := val_mul' hcv hv'
  rw [← hft] at hm
  have e := val_eq hξ' hm hv1
  have e' : (Scheme.stalkClosedPointTo (y' ≫ f)).hom s₀ = κ / c * F (y' ≫ f) := by
    simp only [RingHom.id_apply] at e
    field_simp
    linear_combination e
  rw [← e']
  exact hv
end GlobalTheory.CompanionTheory.Ar.Flat
