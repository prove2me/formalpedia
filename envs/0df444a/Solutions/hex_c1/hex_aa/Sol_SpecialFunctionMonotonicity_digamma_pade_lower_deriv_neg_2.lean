-- Prove2me | solution 2 for SpecialFunctionMonotonicity.digamma_pade_lower_deriv_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:52:31.936922+00:00
-- url     : https://prove2.me/submissions/61f06edc-e8ae-4dd4-a258-c411242ba74b

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Theorems.hex_7d.hex_79.Thm_SpecialFunctionMonotonicity_pow_nonneg_int

open SpecialFunctionMonotonicity

theorem solution (m : Int) (hm : 0 ≤ m) :
    let y := m + 1
    3313600 * y ^ 4 - 531760 * y ^ 2 + 250563
      = 3313600 * m ^ 4 + 13254400 * m ^ 3 + 19349840 * m ^ 2 + 12190880 * m + 3032403 ∧
    0 < 3313600 * y ^ 4 - 531760 * y ^ 2 + 250563 := by
  intro y
  have hid :
      3313600 * y ^ 4 - 531760 * y ^ 2 + 250563
        = 3313600 * m ^ 4 + 13254400 * m ^ 3 + 19349840 * m ^ 2 + 12190880 * m + 3032403 := by
    grind
  have h1 := pow_nonneg_int m hm 1
  have h2 := pow_nonneg_int m hm 2
  have h3 := pow_nonneg_int m hm 3
  have h4 := pow_nonneg_int m hm 4
  exact ⟨hid, by omega⟩
