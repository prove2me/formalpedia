-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Basis.exists_image_element
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:44:33.514594+00:00
-- url     : https://prove2.me/submissions/b88cbafb-5b7e-452a-a8d2-eafdce64ceca

import Mathlib
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
import Definitions.hex_d3.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalExtensionProjectiveModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Basis
namespace GlobalTheory.CompanionTheory.Ar.Basis
theorem _root_.solution {R R' B B' : Type} [CommRing R] [CommRing R'] [AddCommGroup B]
    [Module R B] [AddCommGroup B'] [Module R' B'] (φ : R →+* R') (I : Ideal R) (b : I →ₗ[R] B)
    (io : B →ₛₗ[φ] B') (x : R') (hx : x ∈ I.map φ) :
    ∃ e : B', ∀ a : I, φ a • e = x • io (b a) := by
  have hx' : x ∈ Submodule.span R' (φ '' (I : Set R)) := hx
  induction hx' using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a', ha', rfl⟩ := h
    refine ⟨io (b ⟨a', ha'⟩), fun a => ?_⟩
    have h1 : (a : R) • (⟨a', ha'⟩ : I) = a' • a := Subtype.ext (by simp [mul_comm])
    have h2 : (a : R) • b ⟨a', ha'⟩ = a' • b a := by
      rw [← b.map_smul, ← b.map_smul, h1]
    calc φ a • io (b ⟨a', ha'⟩) = io ((a : R) • b ⟨a', ha'⟩) := (io.map_smulₛₗ _ _).symm
      _ = io (a' • b a) := by rw [h2]
      _ = φ a' • io (b a) := io.map_smulₛₗ _ _
  | zero => exact ⟨0, fun a => by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨e₁, h₁⟩ := hu (by assumption)
    obtain ⟨e₂, h₂⟩ := hv (by assumption)
    exact ⟨e₁ + e₂, fun a => by rw [smul_add, h₁, h₂, add_smul]⟩
  | smul r u _ hu =>
    obtain ⟨e, h⟩ := hu (by assumption)
    exact ⟨r • e, fun a => by rw [smul_comm, h, smul_smul, smul_eq_mul]⟩
end GlobalTheory.CompanionTheory.Ar.Basis
