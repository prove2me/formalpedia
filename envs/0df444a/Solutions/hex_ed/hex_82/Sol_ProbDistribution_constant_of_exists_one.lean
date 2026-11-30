-- Prove2me | solution 1 for ProbDistribution.constant_of_exists_one
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:56:56.968546+00:00
-- url     : https://prove2.me/submissions/5db47b6f-2d91-4e85-ad7b-65e3337bd8da

import Definitions.hex_4d.hex_81.Def_QuantumInfo_ClassicalInfo_Distribution
import Definitions.hex_7a.hex_4c.Def_QuantumInfo_ClassicalInfo_Prob
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

section

/-! # Probabilities

This defines a type `Prob`, which is simply any real number in the interval O to 1.
This then comes with additional statements such as its application to convex sets, and
it makes useful type alias for functions that only make sense on probabilities.

A significant application is in the `Mixable` typeclass, also in this file, which is a
general notion of convex combination that applies to types as opposed to sets;
elements are `Mixable.mix`ed using `Prob`s.
-/

@[expose] public section

noncomputable section

open NNReal

open Classical

namespace Prob

@[simp, norm_cast]
private lemma coe_zero : (0 : Prob).val = 0 :=
  rfl

@[simp, norm_cast]
private lemma coe_one : (1 : Prob).val = 1 :=
  rfl

end Prob
end
end
end

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

section

/-! # Distributions on finite sets

We define the type `Distribution α` on a `Fintype α`. By restricting ourselves to distributoins on
finite types, a lot of notation and casts are greatly simplified.
This suffices for (most) finite-dimensional quantum theory.

-/

@[expose] public section

noncomputable section

open NNReal

open Classical

open BigOperators

namespace ProbDistribution

variable {α β : Type*} [Fintype α] [Fintype β]

@[ext]
private lemma ext {p q : ProbDistribution α} (h : ∀ x, p x = q x) : p = q :=
  DFunLike.ext p q h

@[simp]
private lemma constant_eq {y : α} (x : α) : constant x y = if x = y then 1 else 0 := by
  rfl

end ProbDistribution
end
end
end


/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-! # Distributions on finite sets

We define the type `Distribution α` on a `Fintype α`. By restricting ourselves to distributoins on
finite types, a lot of notation and casts are greatly simplified.
This suffices for (most) finite-dimensional quantum theory.

-/

open NNReal

open Classical

open BigOperators

open ProbDistribution

variable {α β : Type*} [Fintype α] [Fintype β]

theorem solution {D : ProbDistribution α} {x : α} (h : D x = 1) :
    D = ProbDistribution.constant x := by
  ext y
  by_cases h₂ : x = y
  · simp [h, ← h₂]
  · simp only [constant_eq, h₂, ↓reduceIte, Prob.coe_zero]
    by_contra h₃
    replace h₃ : 0 < (D y : ℝ) := by
      linarith (config := {splitNe := true}) only [h₃, @Prob.zero_le_coe (D y)]
    have := D.normalized
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), h, Prob.coe_one] at this
    rw [← Finset.add_sum_erase _ _ (a := y) (by simpa using (Ne.symm h₂))] at this
    have : 0 ≤ ∑ x ∈ Finset.erase (Finset.erase Finset.univ x) y, (D x : ℝ) :=
      Finset.sum_nonneg (fun _ _ ↦ Prob.zero_le_coe)
    linarith
