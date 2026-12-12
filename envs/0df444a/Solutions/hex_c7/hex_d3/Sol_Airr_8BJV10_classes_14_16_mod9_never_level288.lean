-- Prove2me | solution 1 for Airr_8BJV10.classes_14_16_mod9_never_level288
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:37:08.819142+00:00
-- url     : https://prove2.me/submissions/533c25ea-ac88-4468-969c-e06c0db905dd

import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10

theorem solution :
    ∀ x y : Fin 9, x.val % 3 ≠ 2 → y.val % 3 = 1 →
      (1 + 3 * x.val + 2 * (y.val ^ 3)) % 9 ≠ 0 := by
  decide
