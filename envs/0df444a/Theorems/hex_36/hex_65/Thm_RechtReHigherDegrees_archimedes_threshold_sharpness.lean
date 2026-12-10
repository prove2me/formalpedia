-- Prove2me | Theorems.hex_36.hex_65.Thm_RechtReHigherDegrees_archimedes_threshold_sharpness
-- name    : RechtReHigherDegrees.archimedes_threshold_sharpness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:27:51.644263+00:00
-- url     : https://prove2.me/theorems/366558f0-7dee-5199-a474-2271c4e43c1b
-- title:
--   Archimedes threshold sharpness: Theorem 18: Sharpness check of Archimedes integer thresholds at m = 4 and m = 19
-- statement:
--   Theorem 18: Sharpness check of Archimedes integer thresholds at m = 4 and m = 19.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.archimedes_threshold_sharpness` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L245-L248

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.archimedes_threshold_sharpness :
    (2 : Int) * 7 * 7 * 4 < 22 * 22 ∧ 22 * 22 < 2 * 7 * 7 * 5 ∧
    (7 : Int) * 7 * 19 < 2 * 22 * 22 ∧ 2 * 22 * 22 < 7 * 7 * 20 := by sorry
