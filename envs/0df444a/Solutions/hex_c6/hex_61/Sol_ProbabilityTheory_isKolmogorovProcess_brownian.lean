-- Prove2me | solution 1 for ProbabilityTheory.isKolmogorovProcess_brownian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:39:12.030497+00:00
-- url     : https://prove2.me/submissions/b6f7417d-e3b1-49f6-be35-c996072c39fc

import Definitions.hex_17.hex_5b.Def_SourceProof_3dfd4f35a41474c2bba37f54
import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/


open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

open ProbabilityTheory

section IsPreBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

end IsPreBrownianReal

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

end IsBrownianReal

-- for blueprint

-- for blueprint

theorem solution {n : ℕ} (hn : 0 < n) :
    IsKolmogorovProcess brownian gaussianLimit (2 * n) n
      (Nat.doubleFactorial (2 * n - 1)) := by
  first
  | exact Prove2MeSourceProof.h_3dfd4f35a41474c2bba37f54
  | apply Prove2MeSourceProof.h_3dfd4f35a41474c2bba37f54 <;> assumption
