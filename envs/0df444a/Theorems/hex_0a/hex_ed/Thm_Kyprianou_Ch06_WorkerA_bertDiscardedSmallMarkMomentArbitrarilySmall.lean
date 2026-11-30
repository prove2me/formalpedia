-- Prove2me | Theorems.hex_0a.hex_ed.Thm_Kyprianou_Ch06_WorkerA_bertDiscardedSmallMarkMomentArbitrarilySmall
-- name    : Kyprianou.Ch06.WorkerA.bertDiscardedSmallMarkMomentArbitrarilySmall
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:45:40.126656+00:00
-- url     : https://prove2.me/theorems/0aedc5c3-a3da-5c88-b4cf-c9d3d7e133ec
-- title:
--   Discarded positive small mark moment can be arbitrarily small
-- statement:
--   When the first moment below one is finite, for any positive cutoff and tolerance there is a smaller positive cutoff whose discarded first moment is at most that tolerance.
-- source:
--   Maller (2018), specialised bounded variation regularity proof.

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertDiscardedSmallMarkMomentArbitrarilySmall (nu : Measure Real)
    (hfin : (∫⁻ u in Ioo (0 : Real) 1, ENNReal.ofReal u ∂nu) < ⊤)
    (e : Real) (he : 0 < e) (C : ENNReal) (hC : 0 < C) :
    ∃ d : Real, 0 < d ∧ d ≤ e ∧
      (∫⁻ u in Ioo (0 : Real) d, ENNReal.ofReal u ∂nu) ≤ C := by
  sorry
