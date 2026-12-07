-- Prove2me | Theorems.hex_14.hex_74.Thm_Kyprianou_Ch10_Grey_branching_discounted_mesh_root_bounds
-- name    : Kyprianou.Ch10.Grey.branching_discounted_mesh_root_bounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:05:55.001038+00:00
-- url     : https://prove2.me/theorems/1474a380-9ab0-51cc-838e-843fdcd6b0a0
-- title:
--   Fine mesh branching discounts have barriers around the positive root
-- statement:
--   Use the uniform local branching step to stay below an upper barrier and make positive progress until a lower barrier is reached.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Convex.Jensen

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.branching_discounted_mesh_root_bounds (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (hm : ∀ h : Time, Monotone (u h))
    (hk : T.killing = 0) (q r a b : Time) (hq : 0 < q)
    (hr : Mechanism.psi T r = (q : ℝ)) (ha : a < r) (hb : r < b) :
    ∃ ε d : Time, 0 < ε ∧ 0 < d ∧ ∀ h : Time, 0 < h → h < d → ∀ n : ℕ,
      let F := fun z : Time => q*h + (u h z).toNNReal
      min a ((n : Time)*(ε*h)) ≤ (F^[n]) 0 ∧ (F^[n]) 0 ≤ b := by sorry
