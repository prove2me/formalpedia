-- Prove2me | solution 1 for TotallyBounded.coveringNumber_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:52:30.668897+00:00
-- url     : https://prove2.me/submissions/d91c5c1b-2b70-4ac1-893f-fe48483606f3

import Definitions.hex_8c.hex_e5.Def_SourceProof_ec7b55f67f6b0530039367fa
import Definitions.hex_96.hex_26.Def_BrownianMotion_Auxiliary_MeasureTheory_F000_BM8fd8dc52
import Definitions.hex_25.hex_9d.Def_BrownianMotion_Auxiliary_MeasureTheory_F001_BM8fd8dc52
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Covering and packing numbers

### References
- Vershynin, High-Dimensional Probability (section 4.2)
-/


open EMetric Set Metric
open scoped ENNReal NNReal



variable {E : Type*} [PseudoEMetricSpace E] {r ε ε' : ℝ≥0} {A B C : Set E}

theorem solution (hA : TotallyBounded A) {r : ℝ≥0} (hr : r ≠ 0) :
    coveringNumber r A ≠ ⊤:= by
  first
  | exact Prove2MeSourceProof.h_ec7b55f67f6b0530039367fa
  | apply Prove2MeSourceProof.h_ec7b55f67f6b0530039367fa <;> assumption
