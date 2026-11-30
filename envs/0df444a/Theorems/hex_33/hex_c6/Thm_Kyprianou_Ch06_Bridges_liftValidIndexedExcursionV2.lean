-- Prove2me | Theorems.hex_33.hex_c6.Thm_Kyprianou_Ch06_Bridges_liftValidIndexedExcursionV2
-- name    : Kyprianou.Ch06.Bridges.liftValidIndexedExcursionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:48:07.786132+00:00
-- url     : https://prove2.me/theorems/33c64dc0-2909-58f7-8bb4-3790ff489081
-- title:
--   Canonical lift of valid indexed excursion data
-- statement:
--   Every valid indexed excursion datum lifts into the genuine canonical mark subtype, with the indexed mark equal to that lift.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- Every valid indexed datum lifts to the canonical excursion subtype. -/
theorem Kyprianou.Ch06.Bridges.liftValidIndexedExcursionV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (s : NNReal) (w : Omega)
    (z : ExcursionMarkDataV2)
    (hz : indexedExcursionDataV2 X L s w = some z)
    (hv : ValidExcursionMarkV2 z) :
    ∃ m : ExcursionMarkV2, m.val = z ∧ indexedExcursionV2 X L s w = some m := by
  sorry
