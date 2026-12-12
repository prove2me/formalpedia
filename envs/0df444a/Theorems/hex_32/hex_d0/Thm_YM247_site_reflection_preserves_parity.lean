-- Prove2me | Theorems.hex_32.hex_d0.Thm_YM247_site_reflection_preserves_parity
-- name    : YM247.site_reflection_preserves_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:19:41.139608+00:00
-- url     : https://prove2.me/theorems/32d0b026-1e0a-5a03-b427-c87c191551d6
-- title:
--   Site reflection preserves parity: Theorem 6b: Every integer site reflection x |-> 2*c - x preserves parity mod 2,
-- statement:
--   Theorem 6b: Every integer site reflection x |-> 2*c - x preserves parity mod 2,
--       hence preserves both D_4 lattice membership and the omitted-vertex face-orbit parity invariant sigma(T).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.site_reflection_preserves_parity` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L529-L533

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.site_reflection_preserves_parity (c x : Int) :
    (2 * c - x) % 2 = x % 2 := by sorry
