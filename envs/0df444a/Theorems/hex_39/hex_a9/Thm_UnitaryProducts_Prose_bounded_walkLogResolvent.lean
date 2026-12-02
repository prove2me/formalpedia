-- Prove2me | Theorems.hex_39.hex_a9.Thm_UnitaryProducts_Prose_bounded_walkLogResolvent
-- name    : UnitaryProducts.Prose.bounded_walkLogResolvent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:19.739577+00:00
-- url     : https://prove2.me/theorems/39a94bcb-8e5e-55d0-8c9c-6fcc9bafd42a
-- title:
--   Prose: bounded walk Log Resolvent
-- statement:
--   Section 4, proof of the logarithm lemma: compact two-variable resolvent bound.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L86-L93
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L86-L93

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.bounded_walkLogResolvent {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {V : ℝ → A} {S : Set ℝ} (hS : IsCompact S)
    (hV : ContinuousOn V S)
    (hu : ∀ s ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V s - 1))) :
    ∃ C : ℝ, ∀ s ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, ‖walkLogResolvent (V s) u‖ ≤ C := by sorry
