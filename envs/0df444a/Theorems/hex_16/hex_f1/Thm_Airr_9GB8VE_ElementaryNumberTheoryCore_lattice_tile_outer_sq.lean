-- Prove2me | Theorems.hex_16.hex_f1.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_lattice_tile_outer_sq
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.lattice_tile_outer_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:52:38.744618+00:00
-- url     : https://prove2.me/theorems/16f1c0d7-4bab-5a4b-8d99-d91f23846bb5
-- title:
--   Lattice tile outer sq: Theorem D8 (Gauss Circle Outer Unit-Tile Enclosure, Exact Scaled-Integer Form):
-- statement:
--   Theorem D8 (Gauss Circle Outer Unit-Tile Enclosure, Exact Scaled-Integer Form):
--       If lattice center `(a, b) ∈ Z^2` satisfies `a^2 + b^2 ≤ R2` and `(x/q, y/q)` lies in
--       the unit square `[a - 1/2, a + 1/2] × [b - 1/2, b + 1/2]` (`|2x - 2aq| ≤ q`, `|2y - 2bq| ≤ q`,
--       `q > 0`), then writing `D := 2(x^2 + y^2) - (2 R2 + 1) q^2`, either `D ≤ 0` or
--       `D^2 ≤ 8 R2 q^4` — the exact square-free algebraic equivalent of `‖(x/q, y/q)‖_2 ≤ √R2 + 1/√2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.lattice_tile_outer_sq` from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2611-L2719

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.lattice_tile_outer_sq (a b x y q R2 : Int) (hq : 0 < q) (hR : 0 ≤ R2)
    (hin : a * a + b * b ≤ R2)
    (hx : -(q) ≤ 2 * x - 2 * a * q ∧ 2 * x - 2 * a * q ≤ q)
    (hy : -(q) ≤ 2 * y - 2 * b * q ∧ 2 * y - 2 * b * q ≤ q) :
    let D := 2 * (x * x + y * y) - (2 * R2 + 1) * (q * q)
    D ≤ 0 ∨ D * D ≤ 8 * R2 * (q * q) * (q * q) := by sorry
