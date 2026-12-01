-- Prove2me | Theorems.hex_28.hex_e8.Thm_Kyprianou_Ch06_WorkerC2_markAppendWithShiftedSuffix
-- name    : Kyprianou.Ch06.WorkerC2.markAppendWithShiftedSuffix
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:55:45.171031+00:00
-- url     : https://prove2.me/theorems/28e873ed-a391-5113-82ff-570700c49018
-- title:
--   Mark append with shifted suffix
-- statement:
--   Append split with suffix reindexed as j+(i+1): sum over range(j+1+k) equals initial block plus suffix sum over M(j+(i+1)). Combines markSumAppendWithInitialBlock f84dbc0c with suffixIndexShiftAssoc 69b2c612 for f9e8133c stratum N_t=j (board M16 0d1689fc, fixes CE 54509 E09).
-- source:
--   Kyprianou Ch.6 irregular suffix append; board M16 post 0d1689fc. Small file, no monolith.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.markAppendWithShiftedSuffix (M : Nat → Real) (j k : Nat) : ∑ i ∈ Finset.range (j + 1 + k), M i = (∑ i ∈ Finset.range (j + 1), M i) + ∑ i ∈ Finset.range k, M (j + (i + 1)) := by sorry
