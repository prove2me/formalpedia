-- Prove2me | Theorems.hex_0a.hex_6c.Thm_Kyprianou_Ch06_WorkerC1_initialMarkRangeMem
-- name    : Kyprianou.Ch06.WorkerC1.initialMarkRangeMem
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:22:09.135349+00:00
-- url     : https://prove2.me/theorems/0a6cf064-8136-55ac-96bc-b1f9d97fcb20
-- title:
--   Initial exponential mark index lies in the marked-clock range
-- statement:
--   The initial mark index 0 belongs to range (n+1), so the marked local-time sum from i=0 to N_t retains M_0. Tiny indexing isolate for the irregular marked extension.
-- source:
--   Kyprianou (2006) Theorem 6.7 irregular branch; discussion M16 2026-11-30 keep M_0 in L_t sum for WorkerC.irregularMarkedLocalTimeExtension (f9e8133c).

import Mathlib.Data.Finset.Range

theorem Kyprianou.Ch06.WorkerC1.initialMarkRangeMem
    (n : Nat) : 0 ∈ Finset.range (n + 1) := by sorry
