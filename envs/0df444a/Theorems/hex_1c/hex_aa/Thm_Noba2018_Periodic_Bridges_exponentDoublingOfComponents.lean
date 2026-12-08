-- Prove2me | Theorems.hex_1c.hex_aa.Thm_Noba2018_Periodic_Bridges_exponentDoublingOfComponents
-- name    : Noba2018.Periodic.Bridges.exponentDoublingOfComponents
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:11:24.462599+00:00
-- url     : https://prove2.me/theorems/1caaf03c-434a-5b09-88c2-e5fa3de07f1b
-- title:
--   Eventually controlled doubling of a superlinear pure-jump exponent
-- statement:
--   Combine the compensated small-jump bound and bounded large-jump contribution; superlinear growth absorbs the drift and fixed discount.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.exponentDoublingOfComponents (ψ J B : ℝ → ℝ) (c q : ℝ) (hq : 0 ≤ q)
    (hψ : ∀ t > 0, ψ t = c*t + J t + B t)
    (hJ : ∀ t > 0, J (2*t) ≤ 4*J t)
    (hB : ∀ t > 0, B t ≤ 0 ∧ B (2*t) ≤ 0)
    (hBbound : ∃ K : ℝ, ∀ t > 0, -K ≤ B t)
    (hGrowth : Tendsto (fun t : ℝ => ψ t / t) atTop atTop) :
    ∀ᶠ t : ℝ in atTop, ψ (2*t)-q ≤ 8*(ψ t-q) := by sorry
