-- Prove2me | solution 1 for weights_sum_mem_convexTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:17:11.621193+00:00
-- url     : https://prove2.me/submissions/5b999b78-9bcc-4ea3-9188-f0e890ed299c

import Definitions.hex_ab.hex_ab.Def_SourceProof_dcc31fb390bdc7c167cbf47b
import Definitions.hex_36.hex_cf.Def_BrownianMotion_StochasticIntegral_Komlos_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/


variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal


variable [AddCommGroup E] [Module ℝ E]


theorem solution {x y : ℕ → E} (hy : y ∈ convexTail x) {w : ℕ → StdSimplex ℝ ℕ}
    (hw : ∀ n, ∀ m < n, (w n).weights m = 0) :
    (fun n ↦ (w n).weights.sum fun m r ↦ r • y m) ∈ convexTail x := by
  first
  | exact Prove2MeSourceProof.h_dcc31fb390bdc7c167cbf47b
  | apply Prove2MeSourceProof.h_dcc31fb390bdc7c167cbf47b <;> assumption
