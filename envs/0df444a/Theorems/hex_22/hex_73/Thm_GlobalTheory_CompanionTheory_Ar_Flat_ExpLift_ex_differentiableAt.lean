-- Prove2me | Theorems.hex_22.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_ex_differentiableAt
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.ex_differentiableAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:26:26.689615+00:00
-- url     : https://prove2.me/theorems/2273fee9-52ba-449f-bf3e-2297dd35eaac
-- title:
--   Exp Lift: ex differentiable At
-- statement:
--   The Exp Lift construction uses the ex differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLinearLiftOfAdditiveFamily.lean#L196-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLinearLiftOfAdditiveFamily.lean#L196-L203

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.ex_differentiableAt (e : FamExp G M B ψ) {b : Fin n → ℂ} (hb : b ∈ B) (U : G.left.Opens)
    (f : Γ(G.left, U)) (h : ⊤ ≤ (e.ex b 0).left ⁻¹ᵁ U) :
    DifferentiableAt ℂ (fun z => valAt' (e.ex b z).left U f) 0 := by sorry
