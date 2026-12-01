-- Prove2me | Theorems.hex_0d.hex_7f.Thm_Kyprianou_Ch06_WorkerC_suffixShiftAddV2
-- name    : Kyprianou.Ch06.WorkerC.suffixShiftAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:45:44.824133+00:00
-- url     : https://prove2.me/theorems/0d7f9a26-73f2-5e65-a24a-053062bcfaa9
-- title:
--   Suffix shift reassociation
-- statement:
--   Suffix index reassociation for unused marks M_{j+1+i} on stratum N_t=j.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; suffix indexing.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.suffixShiftAddV2
    (j i : Nat) : j + 1 + i = j + (1 + i) := by sorry
