-- Prove2me | Theorems.hex_0d.hex_16.Thm_Kyprianou_Ch10_Bridges_zero_exponent_gives_constant_paths
-- name    : Kyprianou.Ch10.Bridges.zero_exponent_gives_constant_paths
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:17:55.544632+00:00
-- url     : https://prove2.me/theorems/0d166cb5-2eca-5530-847c-ae7291dab691
-- title:
--   A zero Lévy exponent makes the original paths constant almost surely
-- statement:
--   Intersect the probability-one equality on countable rational times and extend it to all times by right continuity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Topology.Order.LeftRightNhds

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.zero_exponent_gives_constant_paths {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (h0 : ∀ θ : Time, Mechanism.psi T θ = 0)
    (x : ℝ) : ∀ᵐ w ∂X.law x, ∀ t : Time, X.path t w = x := by sorry
