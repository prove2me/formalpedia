-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigSplit.isVBOn_inter_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:20:28.912839+00:00
-- url     : https://prove2.me/submissions/97fabc36-7865-45b6-85c2-61bd1a787c90

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Theorems.hex_0c.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_EigSplit_exists_frame_of_proj
import Theorems.hex_70.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_EigSplit_isLocalRing_regAt
import Theorems.hex_a6.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_EigSplit_exists_open_mem_span
import Theorems.hex_a9.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_EigSplit_map_mem_span_elim
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigSplit
open Module NumberField
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.EigSplit
theorem _root_.solution (L : Lat ξ E) (T : Set (Cpt ξ)) (g : ℕ) (e : E →ₗ[Ω] E) (he : e ∘ₗ e = e)
    (hVB : L.IsVBOn T g ⊤) (hs : ∀ p ∈ T, ∀ v ∈ L p, e v ∈ L p) :
    (L.inter (LinearMap.range e)).IsVBOn T (finrank Ω (LinearMap.range e)) (LinearMap.range e) := by
  intro p hp
  obtain ⟨U, hpU, b, hbs, hfr⟩ := hVB p hp
  obtain ⟨hbi, hbp⟩ := hfr p hp hpU
  haveI := isLocalRing_regAt p
  obtain ⟨r, r', f, f', hli, hsp, hsR, hfe, hfe'⟩ :=
    exists_frame_of_proj (regAt ξ p) (L p) b hbi hbs hbp e he (hs p hp)
  have hee : ∀ v, e (e v) = e v := fun v => LinearMap.congr_fun he v
  have hfli : LinearIndependent Ω f := by
    simpa using hli.comp _ Sum.inl_injective
  have hV : Submodule.span Ω (Set.range f) = LinearMap.range e := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨f i, hfe i⟩
    · rintro _ ⟨w, rfl⟩
      exact map_mem_span_elim e f f' hfe hfe' (hsp ▸ Submodule.mem_top)
  have hr : r = finrank Ω (LinearMap.range e) := by
    have := finrank_span_eq_card hfli
    rw [hV, Fintype.card_fin] at this
    exact this.symm
  subst hr
  obtain ⟨U₁, h₁, k₁⟩ := exists_open_mem_span p (Sum.elim f f') b (fun i => by
    rw [← hbp, ← hsR]
    exact Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨U₂, h₂, k₂⟩ := exists_open_mem_span p b (Sum.elim f f') (fun i => by
    rw [hsR, hbp]
    exact Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨U ⊓ U₁ ⊓ U₂, ⟨⟨hpU, h₁⟩, h₂⟩, f, hV, fun q hq hqU => ⟨hfli, ?_⟩⟩
  obtain ⟨⟨hqU0, hqU1⟩, hqU2⟩ := hqU
  have hLq : L q = Submodule.span (regAt ξ q) (Set.range b) := (hfr q hq hqU0).2
  have hspq : Submodule.span (regAt ξ q) (Set.range (Sum.elim f f')) = L q := by
    apply le_antisymm
    · rw [Submodule.span_le, hLq]
      rintro _ ⟨i, rfl⟩
      exact k₁ q hqU1 i
    · rw [hLq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact k₂ q hqU2 i
  apply le_antisymm
  · rintro _ ⟨hv, w, rfl⟩
    have h1 := map_mem_span_elim (e.restrictScalars (regAt ξ q)) f f' hfe hfe' (hspq ▸ hv)
    simpa [hee] using h1
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨?_, f i, hfe i⟩
    rw [← hspq]
    exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
end GlobalTheory.CompanionTheory.Ar.EigSplit
