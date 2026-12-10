-- Prove2me | Theorems.hex_0c.hex_00.Thm_RechtReHigherDegrees_refute_m5_n5
-- name    : RechtReHigherDegrees.refute_m5_n5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:25:31.863056+00:00
-- url     : https://prove2.me/theorems/0c004d87-25c9-57c3-9bea-b4e1dedaa2b9
-- title:
--   Refute m5 n5: Theorem 1: Exact rational refutation at (m=5, n=5, lam=2): f_{5,5}(2) = -19/16 < -1
-- statement:
--   Theorem 1: Exact rational refutation at (m=5, n=5, lam=2): f_{5,5}(2) = -19/16 < -1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.refute_m5_n5` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L73-L79

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.refute_m5_n5 :
    validFamily 5 2 1 ∧
    transferDen 5 5 1 > 0 ∧
    transferNum 5 5 2 1 * 16 = transferDen 5 5 1 * (-19) ∧
    transferNum 5 5 2 1 < -transferDen 5 5 1 := by sorry
