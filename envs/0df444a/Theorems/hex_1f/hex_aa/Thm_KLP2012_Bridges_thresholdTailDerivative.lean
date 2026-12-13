-- Prove2me | Theorems.hex_1f.hex_aa.Thm_KLP2012_Bridges_thresholdTailDerivative
-- name    : KLP2012.Bridges.thresholdTailDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:19:14.647882+00:00
-- url     : https://prove2.me/theorems/1faaf49e-706f-514f-b406-12db3bdc651d
-- title:
--   Continuity and exact derivative of the exponentially weighted threshold criterion
-- statement:
--   Continuity and exact derivative of the exponentially weighted threshold criterion.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem KLP2012.Bridges.thresholdTailDerivative (D : ℝ → ℝ) (r : ℝ)
    (hC : ContinuousOn D (Ioi 0))
    (hI : IntegrableOn (fun u=>Real.exp (-r*u)*D u) (Ioi 0)) :
    let H (b : ℝ) := r*Real.exp (r*b)*∫ y in Ioi b,Real.exp (-r*y)*D y
    ContinuousOn H (Ici 0) ∧ ∀ b>0, HasDerivAt H (r*(H b-D b)) b  := by sorry
