-- Prove2me | solution 1 for ProbabilityTheory.isKolmogorovProcess_preBrownian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:40:38.120022+00:00
-- url     : https://prove2.me/submissions/8e8debe7-d448-42a8-b61c-670520acc42b

import Definitions.hex_77.hex_c1.Def_SourceProof_c3e5ceb869d4bf7c5ba854b1
import Definitions.hex_45.hex_7a.Def_BrownianMotion_Gaussian_BrownianMotion_F002_BM8fd8dc52
import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003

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

theorem solution {n : ℕ} (hn : 0 < n) :
    IsKolmogorovProcess preBrownian gaussianLimit (2 * n) n
      (Nat.doubleFactorial (2 * n - 1)) := by
  first
  | exact Prove2MeSourceProof.h_c3e5ceb869d4bf7c5ba854b1
  | apply Prove2MeSourceProof.h_c3e5ceb869d4bf7c5ba854b1 <;> assumption
