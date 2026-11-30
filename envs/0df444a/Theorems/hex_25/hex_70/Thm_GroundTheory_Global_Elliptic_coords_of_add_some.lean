-- Prove2me | Theorems.hex_25.hex_70.Thm_GroundTheory_Global_Elliptic_coords_of_add_some
-- name    : GroundTheory.Global.Elliptic.coords_of_add_some
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:45:15.782392+00:00
-- url     : https://prove2.me/theorems/257011cb-c62e-5913-85e0-238f439ade95
-- title:
--   Elliptic: coords of add some
-- statement:
--   The Elliptic construction uses the coords of add some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicPoints.lean#L109-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicPoints.lean#L109-L115

import Mathlib
import Definitions.hex_e0.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicGerm
import Definitions.hex_71.hex_5e.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationGroup
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_d9.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {W : WeierstrassCurve ℂ}

theorem GroundTheory.Global.Elliptic.coords_of_add_some {x₁ y₁ x₂ y₂ x₃ y₃ : ℂ} {k₁ : W.toAffine.Nonsingular x₁ y₁}
    {k₂ : W.toAffine.Nonsingular x₂ y₂} {k₃ : W.toAffine.Nonsingular x₃ y₃} (hx : x₁ ≠ x₂)
    (h : Point.some x₁ y₁ k₁ + Point.some x₂ y₂ k₂ = Point.some x₃ y₃ k₃) :
    x₃ = W.toAffine.addX x₁ x₂ ((y₁ - y₂) / (x₁ - x₂)) ∧
      y₃ = W.toAffine.addY x₁ x₂ y₁ ((y₁ - y₂) / (x₁ - x₂)) := by sorry
