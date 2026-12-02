-- Prove2me | Theorems.hex_1d.hex_ca.Thm_UnitaryProducts_Prose_isUnit_walkLogChord_of_centered
-- name    : UnitaryProducts.Prose.isUnit_walkLogChord_of_centered
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:33:23.365602+00:00
-- url     : https://prove2.me/theorems/1dca7ed6-e786-4de6-946f-1556962b9949
-- title:
--   Prose: is Unit walk Log Chord of centered
-- statement:
--   Lemma A.2(ii): every chord of a centered exponential with norm below `π` is
--   invertible, supplying the hypothesis for differentiation of its resolvent integral.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L309-L318
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L309-L318

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.isUnit_walkLogChord_of_centered {H : 𝕄} (hH : H.IsHermitian)
    (hn : ‖H‖ < π) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsUnit (1 + u • (evol H 1 - 1)) := by sorry
