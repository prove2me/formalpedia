-- Prove2me | solution 2 for SpecialFunctionMonotonicity.binet_basel_variance_coeff_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:03:24.489574+00:00
-- url     : https://prove2.me/submissions/ec13ec74-9a42-416a-aff9-0ea512c15a46

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution :
    (3600 - 2520) * 100800 = 12 * 2520 * 3600 ∧
    (43200 - 30240) * 100800 = 30240 * 43200 ∧
    fact 4 * 4200 = 100800 := by
  decide
