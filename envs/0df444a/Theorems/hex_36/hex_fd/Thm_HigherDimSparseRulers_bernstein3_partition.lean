-- Prove2me | Theorems.hex_36.hex_fd.Thm_HigherDimSparseRulers_bernstein3_partition
-- name    : HigherDimSparseRulers.bernstein3_partition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:38:18.287873+00:00
-- url     : https://prove2.me/theorems/36fd3b7c-ec30-5864-96a4-c4701b438247
-- title:
--   Bernstein3 partition: Exact degree-3 Bernstein partition of unity in integer scale `q`:
-- statement:
--   Exact degree-3 Bernstein partition of unity in integer scale `q`:
--   `(q-p)^3 + 3 p (q-p)^2 + 3 p^2 (q-p) + p^3 = q^3` for all `p ≤ q`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HigherDimSparseRulers.bernstein3_partition` from `src/lean/HigherDimSparseRulers.lean` (`ARR-2026-4XQ0BJWKA39NQRY9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases", AIRR.SCIENCE record ARR-2026-4XQ0BJWKA39NQRY9, https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ — src/lean/HigherDimSparseRulers.lean#L329-L353

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem HigherDimSparseRulers.bernstein3_partition (q p : Nat) (hp : p ≤ q) :
    (q - p) * (q - p) * (q - p) +
    3 * p * (q - p) * (q - p) +
    3 * p * p * (q - p) +
    p * p * p = q * q * q := by sorry
