-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieVB.co_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:40:38.621855+00:00
-- url     : https://prove2.me/submissions/757cf408-bfc2-4d88-8088-68c2faa055ae

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
import Theorems.hex_39.hex_2e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieVB_spec_comp__612e66254efe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieVB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {T T' : Type} [CommRing T] [CommRing T']
  {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {J : Spec (CommRingCat.of B) ⟶ G.left} [IsOpenImmersion J]
  {J₀ : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion J₀]
  {x : Spec (CommRingCat.of T) ⟶ X} {ε : B →+* T}
  {M N : Type} [AddCommGroup M] [Module T M] [Module Tᵐᵒᵖ M] [IsCentralScalar T M]
  [AddCommGroup N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
variable {g : ℕ} {d : Fin g → Derivation A B B} {w : Fin g → B →₀ B}
namespace GlobalTheory.CompanionTheory.Ar.LieVB
theorem _root_.solution (l : M →ₗ[T] N) {v : LieEx.ob x M ⟶ G} {y : Fin g → M} (h : Co A J ε w v y) :
    Co A J ε w (LieEx.hom x l ≫ v) (fun i => l (y i)) := by
  obtain ⟨f, e, hf, hy⟩ := h
  refine ⟨(TrivSqZeroExt.map l).toRingHom.comp f, ?_, ⟨fun b => ?_, fun a => ?_⟩, fun i => ?_⟩
  · change Spec.map _ ≫ v.left = _
    rw [e, ← Category.assoc, spec_comp']
  · simpa using hf.1 b
  · simp [hf.2 a]
  · change l (y i) = _
    rw [hy, yco, yco, Finsupp.sum, Finsupp.sum, map_sum]
    simp
end GlobalTheory.CompanionTheory.Ar.LieVB
