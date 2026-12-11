-- Prove2me | solution 1 for SpecialFunctionMonotonicity.wallis_tight_upper_step_d16
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:04:44.538483+00:00
-- url     : https://prove2.me/submissions/24e7363f-ca05-4045-b99d-d37542155cbd

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open SpecialFunctionMonotonicity

theorem solution (n : Nat) :
    (32 * (n + 1) ^ 2 + 24 * (n + 1) + 5) * (2 * n + 1) * (2 * n + 1) ^ 2
      = (32 * n ^ 2 + 24 * n + 5) * (2 * n + 3) * (2 * n + 2) ^ 2 + (6 * n + 1) ∧
    0 < 6 * n + 1 := by
  refine ⟨by ring, by omega⟩
