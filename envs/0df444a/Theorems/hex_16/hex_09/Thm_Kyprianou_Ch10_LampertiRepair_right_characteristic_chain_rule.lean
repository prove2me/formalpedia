-- Prove2me | Theorems.hex_16.hex_09.Thm_Kyprianou_Ch10_LampertiRepair_right_characteristic_chain_rule
-- name    : Kyprianou.Ch10.LampertiRepair.right_characteristic_chain_rule
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:00:37.24326+00:00
-- url     : https://prove2.me/theorems/16097a6a-59ba-52d3-b063-4940fce18830
-- title:
--   The chain rule along a right characteristic needs only local control of the spatial derivative
-- statement:
--   A uniform mean value estimate controls the moving parameter remainder, while the fixed-parameter increment uses its ordinary right derivative.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.right_characteristic_chain_rule (F D : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (t a v : ℝ)
    (ht : HasDerivWithinAt (fun s => F s (p t)) a (Ici t) t)
    (hp : HasDerivWithinAt p v (Ici t) t)
    (hLocal : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ s in 𝓝[Ioi t] t,
      ∀ z : ℝ, ‖z-p t‖ < δ →
        HasDerivAt (F s) (D s z) z ∧ ‖D s z - D t (p t)‖ < ε) :
    HasDerivWithinAt (fun s => F s (p s)) (a + D t (p t) * v) (Ici t) t := by sorry
