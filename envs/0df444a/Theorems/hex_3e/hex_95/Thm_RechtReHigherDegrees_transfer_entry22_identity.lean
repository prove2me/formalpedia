-- Prove2me | Theorems.hex_3e.hex_95.Thm_RechtReHigherDegrees_transfer_entry22_identity
-- name    : RechtReHigherDegrees.transfer_entry22_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:27:33.692859+00:00
-- url     : https://prove2.me/theorems/3e9503fd-f3f2-56c3-a3ca-f78675b4292b
-- title:
--   Transfer entry22 identity: Theorem 15: Exact off-diagonal recurrence simplification:
-- statement:
--   Theorem 15: Exact off-diagonal recurrence simplification:
--       (n*(n - lam) - (lam - 1)*(n - 2)) = (n - 1)*(n + 2 - 2*lam).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.transfer_entry22_identity` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L219-L233

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.transfer_entry22_identity (n lam : Int) :
    n * (n - lam) - (lam - 1) * (n - 2) = (n - 1) * (n + 2 - 2 * lam) := by sorry
