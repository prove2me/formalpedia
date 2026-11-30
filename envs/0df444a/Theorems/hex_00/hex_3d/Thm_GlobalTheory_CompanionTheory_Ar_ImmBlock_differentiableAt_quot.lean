-- Prove2me | Theorems.hex_00.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_ImmBlock_differentiableAt_quot
-- name    : GlobalTheory.CompanionTheory.Ar.ImmBlock.differentiableAt_quot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:39:21.346644+00:00
-- url     : https://prove2.me/theorems/003d25aa-47e2-5148-ad01-6965187efa96
-- title:
--   Imm Block: differentiable At quot
-- statement:
--   The Imm Block construction uses the differentiable At quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicAtlasCoordCompat.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicAtlasCoordCompat.lean#L64-L68

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_fb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBoundStatement
import Definitions.hex_b5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicAtlasCoordCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ImmBlock

theorem GlobalTheory.CompanionTheory.Ar.ImmBlock.differentiableAt_quot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b : E → ℂ} {v : E}
    (ha : DifferentiableAt ℂ a v) (hb : DifferentiableAt ℂ b v) (h : b v ≠ 0) :
    DifferentiableAt ℂ (fun w => a w / b w) v := by sorry
