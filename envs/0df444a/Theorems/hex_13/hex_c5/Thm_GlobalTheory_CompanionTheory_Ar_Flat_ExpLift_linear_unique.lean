-- Prove2me | Theorems.hex_13.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_linear_unique
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.linear_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:54:10.386627+00:00
-- url     : https://prove2.me/theorems/13c5e7a2-0234-4919-a565-1338cf9e2363
-- title:
--   Exp Lift: linear unique
-- statement:
--   The Exp Lift construction uses the linear unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLinearLiftOfAdditiveFamily.lean#L84-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLinearLiftOfAdditiveFamily.lean#L84-L100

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
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.linear_unique {M : Type*} [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (ex : F → M) {r : ℝ} (hr : 0 < r)
    (hinj : ∀ w ∈ ball (0 : F) r, ∀ w' ∈ ball (0 : F) r, ex w = ex w' → w = w')
    (h h' : E →ₗ[ℂ] F) (H : ∀ z, ex (h z) = ex (h' z)) : h = h' := by sorry
