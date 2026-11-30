-- Prove2me | solution 1 for GM.mckay_decomposition_low
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-30T08:44:20.820236+00:00
-- url     : https://prove2.me/submissions/fbf4d9e2-5954-4a4d-8992-9dcd0bf6941e

import Mathlib
import Definitions.hex_ec.hex_a5.Def_GM

theorem solution :
    GM.jCoeff 1 = 1 + 196883 ∧ GM.jCoeff 2 = 1 + 196883 + 21296876 := by
  constructor <;> norm_num [GM.jCoeff]
