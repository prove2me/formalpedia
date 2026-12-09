-- Prove2me | Theorems.hex_1e.hex_44.Thm_ChamberDagSignCore_halfspace_convex
-- name    : ChamberDagSignCore.halfspace_convex
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:51:17.875457+00:00
-- url     : https://prove2.me/theorems/1e4497a0-985b-5482-bd67-90c77366eb1c
-- title:
--   Halfspace convex: Theorem 3 (Universal Affine Half-Space Convexity over Arbitrary Dimension d):
-- statement:
--   Theorem 3 (Universal Affine Half-Space Convexity over Arbitrary Dimension d):
--       If a.x >= b and a.y >= b, then for any nonnegative integer weights l1, l2 >= 0,
--       a.(l1*x + l2*y) >= (l1 + l2)*b.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ChamberDagSignCore.halfspace_convex` from `lean/ChamberDagSignCore.lean` (`ARR-2026-422KRPSP0Q96DTVT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Sign-Vector Kernel and Exact-Rational Certificates for Flag Targets, Quasipolyhedral Non-Attainment, Frame Slices, and Acyclic Chamber DAGs", AIRR.SCIENCE record ARR-2026-422KRPSP0Q96DTVT, https://airr.science/papers/ARR-2026-422KRPSP0Q96DTVT/ (DOI: 10.5281/zenodo.24646515) â€” lean/ChamberDagSignCore.lean#L128-L137

import Definitions.hex_59.hex_a2.Def_ChamberDagSignCore_96DTVT

open ChamberDagSignCore

theorem ChamberDagSignCore.halfspace_convex {d : Nat} (a x y : Fin d → Int) (b l1 l2 : Int)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hx : b ≤ dotFin a x) (hy : b ≤ dotFin a y) :
    (l1 + l2) * b ≤ dotFin a (fun i => l1 * x i + l2 * y i) := by sorry
