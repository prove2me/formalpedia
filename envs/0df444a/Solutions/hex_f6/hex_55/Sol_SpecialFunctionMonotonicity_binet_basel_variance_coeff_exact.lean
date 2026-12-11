-- Prove2me | solution 1 for SpecialFunctionMonotonicity.binet_basel_variance_coeff_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:59:52.409991+00:00
-- url     : https://prove2.me/submissions/4f6faee7-f90f-434c-8068-9b439dad4ed1

import Mathlib
import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
open SpecialFunctionMonotonicity

theorem solution :
    (3600 - 2520) * 100800 = 12 * 2520 * 3600 ∧
    (43200 - 30240) * 100800 = 30240 * 43200 ∧
    fact 4 * 4200 = 100800 := by
  refine ⟨by norm_num, by norm_num, by decide⟩
