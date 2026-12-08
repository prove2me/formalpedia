-- Prove2me | Theorems.hex_15.hex_cc.Thm_LoeffenRenaud2010_Bridges_actual_raw_barrier_regularity
-- name    : LoeffenRenaud2010.Bridges.actual_raw_barrier_regularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:00:14.018272+00:00
-- url     : https://prove2.me/theorems/15ccea80-2bcf-5dd5-8dc2-5ae0df6e2df5
-- title:
--   The raw barrier candidate has a twice differentiable base and locally Lipschitz slope
-- statement:
--   The derivative is the explicit affine combination of the scale and its primitive, plus a multiple of the scale derivative.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_raw_barrier_regularity (W : ℝ → ℝ) (q m S K : ℝ)
    (hM : Monotone W) (h0 : ∀ t, 0 ≤ W t) (hN : ∀ t < 0, W t=0)
    (hC : ContinuousOn W (Ici 0)) (hC1 : ContDiffOn ℝ 1 W (Ioi 0))
    (hL : LoeffenRenaud2010.LocallyLipschitzDerivative W) :
    let B := LoeffenRenaud2010.base W q m S K
    ContinuousOn B (Ici 0) ∧ ContDiffOn ℝ 2 B (Ioi 0) ∧
      ∀ c : ℝ, LoeffenRenaud2010.LocallyLipschitzDerivative (fun t => B t+c*W t) := by
  sorry
