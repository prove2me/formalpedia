-- Prove2me | solution 1 for ZNReflectionPositivity.hermite_interlacing_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:25:19.994626+00:00
-- url     : https://prove2.me/submissions/b2069e03-3fe0-4523-b82a-11b9a7ce3d0c

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution :
    hermiteHe 2 1 = 0 ∧ hermiteHe 3 1 = -2 ∧ hermiteHe 3 2 = 2 ∧ hermiteHe 4 2 = -5 := by
  decide
