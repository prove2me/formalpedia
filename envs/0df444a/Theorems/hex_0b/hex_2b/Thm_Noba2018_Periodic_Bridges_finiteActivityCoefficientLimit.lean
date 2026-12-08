-- Prove2me | Theorems.hex_0b.hex_2b.Thm_Noba2018_Periodic_Bridges_finiteActivityCoefficientLimit
-- name    : Noba2018.Periodic.Bridges.finiteActivityCoefficientLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:10:51.747051+00:00
-- url     : https://prove2.me/theorems/0b2b2576-3a3c-57a7-b6ce-0b52bcb0470e
-- title:
--   Finite Activity Coefficient Limit
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
open Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.finiteActivityCoefficientLimit (θ : ℝ → ℝ) (d k : ℝ) (hd : 0 < d) (hk : k ≠ 0)
    (hθ : Tendsto θ atTop atTop)
    (hK : Tendsto (fun r => d*θ r-r) atTop (𝓝 k)) :
    Tendsto (fun r => r/(θ r*d)) atTop (𝓝 1) ∧
      Tendsto (fun r => r/(θ r*(θ r-r/d))) atTop (𝓝 (d^2/k)) := by sorry
