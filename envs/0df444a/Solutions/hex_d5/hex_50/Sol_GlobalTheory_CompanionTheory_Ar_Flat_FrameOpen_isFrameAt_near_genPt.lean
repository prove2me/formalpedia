-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrameOpen.isFrameAt_near_genPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:34.568839+00:00
-- url     : https://prove2.me/submissions/4ac05394-1106-4d4d-b5b5-c6bb25f54a4e

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_96.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameNearGenericPoint
import Theorems.hex_42.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrameOpen_exists_open_forall_mem_regAt
import Theorems.hex_a4.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrameOpen_span_regAt_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrameOpen
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrameOpen
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (L : Lat ξ E) (T : Set (Cpt ξ)) (r : ℕ) (V : Submodule Ω E) (b : Fin r → E), IsCptGen ξ → (⟨genPt ξ, specializes_rfl⟩ : Cpt ξ) ∈ T → L.IsVBOn T r V → LinearIndependent Ω b → Submodule.span Ω (Set.range b) = V → ∃ W : X.Opens, genPt ξ ∈ W ∧ ∀ q ∈ T, q.1 ∈ W → L.IsFrameAt b q := by
  classical
  intro X Ω _ ξ E _ _ L T r V b hξ hT hVB hb hspan
  obtain ⟨U, hU, e, he, hfr⟩ := hVB _ hT
  have hbe : ∀ i, ∃ c : Fin r → Ω, ∑ j, c j • e j = b i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (he ▸ hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
  have heb : ∀ i, ∃ c : Fin r → Ω, ∑ j, c j • b j = e i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (hspan ▸ he ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose M hM using hbe
  choose N hN using heb
  let S : Finset Ω := Finset.univ.image (fun ij : Fin r × Fin r => M ij.1 ij.2) ∪
    Finset.univ.image (fun ij : Fin r × Fin r => N ij.1 ij.2)
  obtain ⟨W, hW, H⟩ := exists_open_forall_mem_regAt hξ S
  refine ⟨U ⊓ W, ⟨hU, hW⟩, fun q hq hqW => ⟨hb, ?_⟩⟩
  have hMr : ∀ i j, M i j ∈ regAt ξ q := fun i j => H q hqW.2 _
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩))
  have hNr : ∀ i j, N i j ∈ regAt ξ q := fun i j => H q hqW.2 _
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩))
  rw [(hfr q hq hqW.1).2]
  exact le_antisymm (span_regAt_le q e b N hN hNr) (span_regAt_le q b e M hM hMr)
end GlobalTheory.CompanionTheory.Ar.Flat.FrameOpen
