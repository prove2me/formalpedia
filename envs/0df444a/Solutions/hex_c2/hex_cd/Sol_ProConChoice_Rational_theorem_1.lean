-- Prove2me | solution 1 for ProConChoice.Rational.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T13:45:26.002035+00:00
-- url     : https://prove2.me/submissions/1ad24bc8-ace1-410b-b52c-4d4b26869a86

import Mathlib
import Definitions.hex_38.hex_15.Def_ProConChoice_Rational_Model
import Theorems.hex_c2.hex_7f.Thm_ProConChoice_Rational_remark_1

open ProConChoice.Rational

theorem solution {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset X → X) (hC : IsChoiceFunction C) : ProConRational C := by
  obtain ⟨M, hM⟩ := remark_1 C hC
  refine ⟨hC, M, fun S hS x hx => ?_⟩
  have h := hM S hS x hx
  split_ifs at h with hcx
  · simp only [hcx, true_iff]
    omega
  · simp only [hcx, false_iff, not_lt]
    omega
