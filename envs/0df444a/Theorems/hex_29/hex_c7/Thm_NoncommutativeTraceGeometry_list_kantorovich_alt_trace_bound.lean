-- Prove2me | Theorems.hex_29.hex_c7.Thm_NoncommutativeTraceGeometry_list_kantorovich_alt_trace_bound
-- name    : NoncommutativeTraceGeometry.list_kantorovich_alt_trace_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:13:18.358323+00:00
-- url     : https://prove2.me/theorems/29c79a76-751a-5521-833a-512e80e4558e
-- title:
--   List kantorovich alt trace bound (ARR-2026-5GEASVF4F98QS8D2)
-- statement:
--   Formalized theorem `NoncommutativeTraceGeometry.list_kantorovich_alt_trace_bound` from **Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry** (`ARR-2026-5GEASVF4F98QS8D2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NoncommutativeTraceGeometry.lean` (`ARR-2026-5GEASVF4F98QS8D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry", AIRR.SCIENCE record ARR-2026-5GEASVF4F98QS8D2, https://airr.science/papers/ARR-2026-5GEASVF4F98QS8D2/ — src/lean/NoncommutativeTraceGeometry.lean#L85-L141

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem NoncommutativeTraceGeometry.list_kantorovich_alt_trace_bound
    (kA kB TrAB2 : Int) (modes : List (Int × Int × Int))
    (hmodes : ∀ t ∈ modes, 0 ≤ t.1 ∧ 4 * kB * t.2.1 ≤ (kB + 1) ^ 2 * t.2.2)
    (hoff :
      2 * kA * weightedSum modes (fun t => t.2.1)
        + (kA - 1) ^ 2 * weightedSum modes (fun t => t.2.2)
      ≤ (kA ^ 2 + 1) * TrAB2) :
    ((kA ^ 2 + 1) * (kB + 1) ^ 2 - (kA - 1) ^ 2 * (kB - 1) ^ 2)
      * weightedSum modes (fun t => t.2.1)
    ≤ (kA ^ 2 + 1) * (kB + 1) ^ 2 * TrAB2 := by sorry
