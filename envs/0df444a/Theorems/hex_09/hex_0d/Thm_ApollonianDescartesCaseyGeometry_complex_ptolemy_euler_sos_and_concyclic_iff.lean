-- Prove2me | Theorems.hex_09.hex_0d.Thm_ApollonianDescartesCaseyGeometry_complex_ptolemy_euler_sos_and_concyclic_iff
-- name    : ApollonianDescartesCaseyGeometry.complex_ptolemy_euler_sos_and_concyclic_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:11:58.994968+00:00
-- url     : https://prove2.me/theorems/090dae84-ecb1-59e2-b13b-93260e7c2a07
-- title:
--   Complex ptolemy euler sos and concyclic iff: **Theorem 12** (`complex_ptolemy_euler_sos_and_concyclic_iff`):
-- statement:
--   **Theorem 12** (`complex_ptolemy_euler_sos_and_concyclic_iff`):
--       Exact complex Ptolemy-Euler identity and norm-Lagrange SOS:
--       setting `u = (z₁-z₂)*(z₃-z₄)`, `v = (z₁-z₄)*(z₂-z₃)`, `w = (z₁-z₃)*(z₂-z₄)` over `Z[i]`,
--       (i) `u + v = w`;
--       (ii) `|u|^2*|v|^2 - Re(u*conj(v))^2 = Im(u*conj(v))^2 ≥ 0`;
--       (iii) `(|w|^2 - |u|^2 - |v|^2)^2 = 4*Re(u*conj(v))^2 ≤ 4*|u|^2*|v|^2`, with equality
--             `(|w|^2 - |u|^2 - |v|^2)^2 = 4*|u|^2*|v|^2` iff `Im(u*conj(v)) = 0` (concyclic/collinear),
--             and `|w|^2 - |u|^2 - |v|^2 = 2*Re(u*conj(v)) ≥ 0` iff `Re(u*conj(v)) ≥ 0` (cyclic order).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.complex_ptolemy_euler_sos_and_concyclic_iff` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L503-L546

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.complex_ptolemy_euler_sos_and_concyclic_iff (z1 z2 z3 z4 : Int × Int) :
    let u := cmul (csub z1 z2) (csub z3 z4);
    let v := cmul (csub z1 z4) (csub z2 z3);
    let w := cmul (csub z1 z3) (csub z2 z4);
    let uv := cmul u (cconj v);
    cadd u v = w ∧
    cnorm2 u * cnorm2 v - uv.1 ^ 2 = uv.2 ^ 2 ∧
    uv.1 ^ 2 ≤ cnorm2 u * cnorm2 v ∧
    cnorm2 w - cnorm2 u - cnorm2 v = 2 * uv.1 ∧
    ((cnorm2 w - cnorm2 u - cnorm2 v) ^ 2 = 4 * cnorm2 u * cnorm2 v ↔ uv.2 = 0) := by sorry
