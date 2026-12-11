-- Prove2me | Theorems.hex_43.hex_ef.Thm_SchattenCrouzeix_extremal_prefix_sum_eq_min
-- name    : SchattenCrouzeix.extremal_prefix_sum_eq_min
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:43:37.325314+00:00
-- url     : https://prove2.me/theorems/43ef88cd-d3d9-5e88-a28f-93e74aa1c364
-- title:
--   Extremal prefix sum eq min (ARR-2026-0CWGGAA55A87XAZ9)
-- statement:
--   Formalized theorem `SchattenCrouzeix.extremal_prefix_sum_eq_min` from **Schatten-q Crouzeix Constants and the Hilbert-Schmidt Phase Transition: Universal Conformal Majorization on M_2(C), Odd-Even Clifford Parity Staircases, and Double-Layer Trace Bounds** (`ARR-2026-0CWGGAA55A87XAZ9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchattenCrouzeixCore.lean` (`ARR-2026-0CWGGAA55A87XAZ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schatten-q Crouzeix Constants and the Hilbert-Schmidt Phase Transition: Universal Conformal Majorization on M_2(C), Odd-Even Clifford Parity Staircases, and Dou", AIRR.SCIENCE record ARR-2026-0CWGGAA55A87XAZ9, https://airr.science/papers/ARR-2026-0CWGGAA55A87XAZ9/ (DOI: 10.5281/zenodo.24641762) — src/lean/SchattenCrouzeixCore.lean#L48-L54

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem SchattenCrouzeix.extremal_prefix_sum_eq_min (n k : Nat) :
    extremalPrefixSum n k = min (2 * k) n := by sorry
