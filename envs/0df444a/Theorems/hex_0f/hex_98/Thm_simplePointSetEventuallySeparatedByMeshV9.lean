-- Prove2me | Theorems.hex_0f.hex_98.Thm_simplePointSetEventuallySeparatedByMeshV9
-- name    : simplePointSetEventuallySeparatedByMeshV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T10:00:52.332999+00:00
-- url     : https://prove2.me/theorems/0f988175-978e-5eaa-9446-b7a2b98f4ed2
-- title:
--   Shrinking time meshes eventually separate any finite simple point configuration
-- statement:
--   For any finite collection of points with distinct labels, every sufficiently fine shrinking-diameter mesh places all points in distinct cells.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.MetricSpace.Basic
open Filter Set
set_option autoImplicit false

theorem simplePointSetEventuallySeparatedByMeshV9
    {E : Type} {T : Type} [MetricSpace T]
    (A : Finset E) (label : E → T)
    (hLabel : Set.InjOn label (A : Set E))
    {Cell : Type} (cell : Nat → T → Cell) (ε : Nat → ℝ)
    (hε : Tendsto ε atTop (nhds 0))
    (hDiameter : ∀ n x y, cell n x = cell n y → dist x y ≤ ε n) :
    ∀ᶠ n in atTop, Set.InjOn (fun a => cell n (label a)) (A : Set E) := by sorry
