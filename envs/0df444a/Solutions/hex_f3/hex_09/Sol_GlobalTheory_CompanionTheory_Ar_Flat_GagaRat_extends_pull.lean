-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GagaRat.extends_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:03:35.940313+00:00
-- url     : https://prove2.me/submissions/c5fb3ba9-5f2c-4f10-b39b-d2eb89011ec1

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
import Theorems.hex_06.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_val_pull
import Theorems.hex_8f.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_gen_near
import Theorems.hex_b3.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_reg_of_two_gens
import Theorems.hex_85.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_centre_mem
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_top_le_of_centre_mem
import Theorems.hex_a8.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_isHolTo_comp
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_spMap_id
import Theorems.hex_41.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_val_pull
import Theorems.hex_3e.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaC_IsChart_mono
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_05.hex_64.Thm_GlobalTheory_top_le_preimage_comp
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_1e.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isHolTo_comp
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
theorem _root_.solution {K : Type} [Field K] {σ : K →+* ℂ} {s : X ⟶ Sp K} {s' : X' ⟶ Sp ℂ} {ξ : Sp Ω ⟶ X}
    {ξ' : Sp Ω' ⟶ X'} {f : X' ⟶ X} {i : Ω →+* Ω'} (hc : f ≫ s = s' ≫ spMap σ) (hD : Dominates ξ' ξ f i)
    (hξ' : IsCptGen ξ') {L : Lat ξ Ω} (hVB : L.IsVB 1 ⊤) {W : X.Opens} {F : (Sp ℂ ⟶ X) → ℂ}
    (hW1 : ∀ p : Cpt ξ, p.1 ∈ W → L.IsGenAt p 1) {t : Ω} (x' : Sp ℂ ⟶ X') (h : genPt ξ ⤳ centre (x' ≫ f))
    (ht : L.IsGenAt ⟨centre (x' ≫ f), h⟩ t) (hE : ExtendsUnitAt s σ ξ W F t (x' ≫ f)) :
    ExtendsUnitAt s' (RingHom.id ℂ) ξ' (f ⁻¹ᵁ W) (fun y => F (y ≫ f)) (i t) x' := by
  intro m B y hB hy hs b₀ hb₀ hy₀
  obtain ⟨V, hV, hq⟩ := gen_near hVB ht
  have hol := isHolTo_comp f hy
  have hyb : ∀ b ∈ B, (y b ≫ f) ≫ s = spMap σ := fun b hb => by
    rw [Category.assoc, hc, ← Category.assoc, hs b hb, spMap_id, Category.id_comp]
  obtain ⟨ε, g, hε, hd, hg, H⟩ := hE m B (fun b => y b ≫ f) hB hol hyb b₀ hb₀ (by simp only [hy₀])
  have hopen := (hol V (0 : Γ(X, V))).1
  have hb₀' : b₀ ∈ {b ∈ B | ⊤ ≤ (y b ≫ f) ⁻¹ᵁ V} :=
    ⟨hb₀, top_le_of_centre_mem (by rw [hy₀]; exact hV)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen b₀ hb₀'
  refine ⟨min ε δ, g, lt_min hε hδ, hd.mono (ball_subset_ball (min_le_left _ _)), hg, ?_⟩
  rintro b ⟨hbB, hbε⟩ hW r hr
  have hbV := (hball (ball_subset_ball (min_le_right _ _) hbε)).2
  have h' : genPt ξ' ⤳ centre (y b) := hr.choose
  have hcen : genPt ξ ⤳ centre (y b ≫ f) := hD.specializes ⟨centre (y b), h'⟩
  have hW' : ⊤ ≤ (y b ≫ f) ⁻¹ᵁ W := (GlobalTheory.top_le_preimage_comp _ _ _).2 hW
  obtain ⟨s₀, hs₀⟩ := reg_of_two_gens (hW1 ⟨centre (y b ≫ f), hcen⟩ (centre_mem hW'))
    (hq ⟨centre (y b ≫ f), hcen⟩ (centre_mem hbV))
  have hv : ValAt ξ (y b ≫ f) t ((Scheme.stalkClosedPointTo (y b ≫ f)).hom s₀) := ⟨hcen, s₀, hs₀, rfl⟩
  have e := val_eq hξ' (val_pull hD (y b) h' hv) hr
  have H' := H b ⟨hbB, ball_subset_ball (min_le_left _ _) hbε⟩ hW' _ hv
  rw [e] at H'
  exact H'
end GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
