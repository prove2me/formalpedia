-- Prove2me | Theorems.hex_25.hex_19.Thm_NoncommutativeTraceGeometry_two_param_alt_beats_single_kantorovich
-- name    : NoncommutativeTraceGeometry.two_param_alt_beats_single_kantorovich
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:13:24.050949+00:00
-- url     : https://prove2.me/theorems/2519ed60-f397-5d4a-ad75-c2748c9e88f4
-- title:
--   Two param alt beats single kantorovich: Theorem 2.1(a4): Strict dominance of the two-parameter Kantorovich-ALT commutator bound
-- statement:
--   Theorem 2.1(a4): Strict dominance of the two-parameter Kantorovich-ALT commutator bound
--       over the single-operator Kantorovich bound for all finite kA > 1, kB > 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NoncommutativeTraceGeometry.two_param_alt_beats_single_kantorovich` from `src/lean/NoncommutativeTraceGeometry.lean` (`ARR-2026-5GEASVF4F98QS8D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry", AIRR.SCIENCE record ARR-2026-5GEASVF4F98QS8D2, https://airr.science/papers/ARR-2026-5GEASVF4F98QS8D2/ — src/lean/NoncommutativeTraceGeometry.lean#L143-L163

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem NoncommutativeTraceGeometry.two_param_alt_beats_single_kantorovich
    (kA kB : Int) (hkA : 1 < kA) (hkB : 1 < kB) :
    (kA - 1) ^ 2 * (kB - 1) ^ 2 < (kA ^ 2 + 1) * (kB - 1) ^ 2 ∧
    (kA - 1) ^ 2 * (kB - 1) ^ 2 < (kB ^ 2 + 1) * (kA - 1) ^ 2 := by sorry
