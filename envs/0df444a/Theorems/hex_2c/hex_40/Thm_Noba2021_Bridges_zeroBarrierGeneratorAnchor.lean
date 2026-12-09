-- Prove2me | Theorems.hex_2c.hex_40.Thm_Noba2021_Bridges_zeroBarrierGeneratorAnchor
-- name    : Noba2021.Bridges.zeroBarrierGeneratorAnchor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:38.072734+00:00
-- url     : https://prove2.me/theorems/2c40616e-8e54-5833-921a-38c4ac6008aa
-- title:
--   Zero-width reserve pins the generator value at the origin
-- statement:
--   Since the controlled reserve is identically zero, its discounted generator occupation is g(0)/q.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.zeroBarrierGeneratorAnchor {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℝ) (g : ℝ → ℝ) (q : ℝ) (hq : 0<q)
    (hY : ∀ᵐ ω ∂P, ∀ t≥0,Y t ω=0)
    (hOcc : (∫ ω, ∫ t in Ici (0:ℝ),Real.exp (-q*t)*g (Y t ω) ∂(volume : Measure ℝ) ∂P)=0) :
    g 0=0 := by sorry
