-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocHom.map_away_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:03:15.789408+00:00
-- url     : https://prove2.me/submissions/069dabf3-a29b-4d54-a191-17d5eeb9ee1f

import Mathlib
import Definitions.hex_4e.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHom
variable {R : Type*} [CommRing R]
namespace GlobalTheory.CompanionTheory.LocHom
theorem _root_.solution {f : R} {P D : Type*} [AddCommGroup P] [Module R P]
    [Module (Localization.Away f) P] [IsScalarTower R (Localization.Away f) P]
    [CommRing D] [Algebra R D] (ρ : Localization.Away f →ₐ[R] D) (φ : P →ₗ[R] D)
    (a : Localization.Away f) (p : P) : φ (a • p) = ρ a * φ p := by
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (Submonoid.powers f) a
  simp only at hrs
  have hs : IsUnit (algebraMap R D s) := by
    have := (IsLocalization.map_units (Localization.Away f) s).map ρ
    rwa [AlgHom.commutes] at this
  have h1 : (s : R) • (a • p) = r • p := by
    rw [← algebraMap_smul (Localization.Away f) (s : R), ← algebraMap_smul (Localization.Away f) r,
      ← hrs, smul_smul, mul_comm]
  have h2 : (s : R) • φ (a • p) = r • φ p := by rw [← map_smul, h1, map_smul]
  rw [Algebra.smul_def, Algebra.smul_def] at h2
  have h3 := congrArg ρ hrs
  rw [map_mul, AlgHom.commutes, AlgHom.commutes] at h3
  apply hs.mul_right_injective
  show algebraMap R D s * _ = algebraMap R D s * _
  linear_combination h2 - φ p * h3
end GlobalTheory.CompanionTheory.LocHom
