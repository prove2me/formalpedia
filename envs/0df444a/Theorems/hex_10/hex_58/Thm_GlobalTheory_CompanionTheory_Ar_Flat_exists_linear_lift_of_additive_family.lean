-- Prove2me | Theorems.hex_10.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_linear_lift_of_additive_family
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.exists_linear_lift_of_additive_family
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:57:24.91624+00:00
-- url     : https://prove2.me/theorems/1058323f-6cb0-44ac-943b-51cbd2329d77
-- title:
--   Flat: exists linear lift of additive family
-- statement:
--   The Flat construction uses the exists linear lift of additive family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLinearLiftOfAdditiveFamily.lean#L306-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLinearLiftOfAdditiveFamily.lean#L306-L339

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open ExpLift

theorem GlobalTheory.CompanionTheory.Ar.Flat.exists_linear_lift_of_additive_family : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (g n : ℕ) (M : LieModel G (𝟙 (Sp R)) (Fin g → R)) (B : Set (Fin n → ℂ)) (ψ : (Fin n → ℂ) → (R →+* ℂ)) (e : FamExp G M B ψ) (m : ℕ) (B' : Set (Fin n → ℂ)) (u : ∀ b : Fin n → ℂ, (Fin m → ℂ) → (Over.mk (spMap (ψ b)) ⟶ G)), IsOpen B' → B' ⊆ B → (∀ b ∈ B', ∀ z w, u b (z + w) = u b z * u b w) → IsHolTo (B' ×ˢ Set.univ) (fun bz : (Fin n → ℂ) × (Fin m → ℂ) => (u bz.1 bz.2).left) → ∃ h : (Fin n → ℂ) → ((Fin m → ℂ) →ₗ[ℂ] (Fin g → ℂ)), (∀ z, DifferentiableOn ℂ (fun b => h b z) B') ∧ ∀ b ∈ B', (∀ z, e.ex b (h b z) = u b z) ∧ (∀ h' : (Fin m → ℂ) →ₗ[ℂ] (Fin g → ℂ), (∀ z, e.ex b (h' z) = u b z) → h' = h b) ∧ ∀ z v, IsDerivAt0 (fun z => (u b z).left) z v ↔ IsDerivAt0 (fun z => (e.ex b z).left) (h b z) v := by sorry
