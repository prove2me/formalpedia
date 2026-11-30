-- Prove2me | solution 1 for ProbabilityTheory.IsBrownianReal.mk_ae_forall_eq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:27:53.660134+00:00
-- url     : https://prove2.me/submissions/f28580fa-acbf-4b4c-a5dd-f813b64f37ed

import Theorems.hex_72.hex_3d.Thm_ProbabilityTheory_IsPreBrownianReal_continuous_mk
import Theorems.hex_70.hex_71.Thm_ProbabilityTheory_IsPreBrownianReal_isBrownianReal_mk
import Theorems.hex_79.hex_1c.Thm_ProbabilityTheory_IsPreBrownianReal_mk_ae_eq
import Theorems.hex_9c.hex_50.Thm_indistinguishable_of_modification
import Definitions.hex_13.hex_83.Def_BrownianMotion_Gaussian_BrownianMotion_F000_BM8fd8dc52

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


variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

theorem solution (h : IsBrownianReal X P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (h.toIsPreBrownianReal.mk) t ω = X t ω := by
  apply indistinguishable_of_modification _ h.cont h.toIsPreBrownianReal.mk_ae_eq
  exact .of_forall h.toIsPreBrownianReal.continuous_mk
