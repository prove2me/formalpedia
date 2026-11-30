-- Prove2me | Theorems.hex_25.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_exists_local_linear
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.exists_local_linear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:53:52.115266+00:00
-- url     : https://prove2.me/theorems/25bd12ef-c3ba-4a7f-859a-3ff3267771f7
-- title:
--   Exp Lift: exists local linear
-- statement:
--   The Exp Lift construction uses the exists local linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLinearLiftOfAdditiveFamily.lean#L245-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLinearLiftOfAdditiveFamily.lean#L245-L266

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {g n : ℕ}
  {M : LieModel G (𝟙 (Sp R)) (Fin g → R)} {B : Set (Fin n → ℂ)} {ψ : (Fin n → ℂ) → (R →+* ℂ)}

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.exists_local_linear (e : FamExp G M B ψ) {m : ℕ} {B' : Set (Fin n → ℂ)}
    (u : ∀ b : Fin n → ℂ, (Fin m → ℂ) → (Over.mk (spMap (ψ b)) ⟶ G)) (hsub : B' ⊆ B)
    (hu : ∀ b ∈ B', ∀ z w, u b (z + w) = u b z * u b w)
    (hhol : IsHolTo (B' ×ˢ Set.univ) (fun bz : (Fin n → ℂ) × (Fin m → ℂ) => (u bz.1 bz.2).left))
    {b₀ : Fin n → ℂ} (hb₀ : b₀ ∈ B') :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ b₀ ∈ W ∧ W ⊆ B' ∧
      ∃ hl : (Fin n → ℂ) → ((Fin m → ℂ) →ₗ[ℂ] (Fin g → ℂ)), (∀ b ∈ W, ∀ z, e.ex b (hl b z) = u b z) ∧
        ∀ z, DifferentiableOn ℂ (fun b => hl b z) W := by sorry
