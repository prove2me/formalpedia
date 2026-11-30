-- Prove2me | solution 1 for measure_add_ge_le_add_measure_ge
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:10:22.569363+00:00
-- url     : https://prove2.me/submissions/bd58e056-0596-4551-baf9-c6cddeed9e5d

import Definitions.hex_7a.hex_5e.Def_SourceProof_eaa1ae973c34e3b4caf7eab3
import Definitions.hex_a7.hex_db.Def_BrownianMotion_Continuity_IsKolmogorovProcess_F000_BM8fd8dc52
import Mathlib.Data.Set.FiniteExhaustion

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/


open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

theorem solution {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ≥0∞} {x u : ℝ≥0∞} (hu : u ≤ x) :
    P {ω | x ≤ f ω + g ω} ≤ P {ω | u ≤ f ω} + P {ω | x - u ≤ g ω} := by
  first
  | exact Prove2MeSourceProof.h_eaa1ae973c34e3b4caf7eab3
  | apply Prove2MeSourceProof.h_eaa1ae973c34e3b4caf7eab3 <;> assumption
