-- Prove2me | solution 1 for SpecialFunctionMonotonicity.digamma_pade_lower_deriv_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:01:36.980529+00:00
-- url     : https://prove2.me/submissions/d1915c5a-73d3-4907-8e5a-abe3d6ee7796

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open SpecialFunctionMonotonicity

theorem solution (m : Int) (hm : 0 ≤ m) :
    let y := m + 1
    3313600 * y ^ 4 - 531760 * y ^ 2 + 250563
      = 3313600 * m ^ 4 + 13254400 * m ^ 3 + 19349840 * m ^ 2 + 12190880 * m + 3032403 ∧
    0 < 3313600 * y ^ 4 - 531760 * y ^ 2 + 250563 := by
  intro y
  have h1 : 3313600 * y ^ 4 - 531760 * y ^ 2 + 250563
      = 3313600 * m ^ 4 + 13254400 * m ^ 3 + 19349840 * m ^ 2 + 12190880 * m + 3032403 := by
    simp only [y]; ring
  refine ⟨h1, ?_⟩
  rw [h1]; positivity
