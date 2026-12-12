-- Prove2me | Theorems.hex_16.hex_51.Thm_YM247_sympB_triangle_circulation
-- name    : YM247.sympB_triangle_circulation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:18:04.792526+00:00
-- url     : https://prove2.me/theorems/1651b68e-c5b2-5a76-a016-352e027d62e2
-- title:
--   Symp B triangle circulation: Theorem 1d: Exact circulation identity on every triangle (x, x+r1, x+r2):
-- statement:
--   Theorem 1d: Exact circulation identity on every triangle (x, x+r1, x+r2):
--       A(x, r1) + A(x+r1, r2-r1) + A(x+r2, -r2) = r1^T B r2, independent of base site x.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.sympB_triangle_circulation` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L114-L151

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.sympB_triangle_circulation (x r1 r2 : Vec4) :
    let add4 (a b : Vec4) : Vec4 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
    let sub4 (a b : Vec4) : Vec4 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)
    let neg4 (a : Vec4) : Vec4 := (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2)
    sympB x r1 + sympB (add4 x r1) (sub4 r2 r1) + sympB (add4 x r2) (neg4 r2) = sympB r1 r2 := by sorry
