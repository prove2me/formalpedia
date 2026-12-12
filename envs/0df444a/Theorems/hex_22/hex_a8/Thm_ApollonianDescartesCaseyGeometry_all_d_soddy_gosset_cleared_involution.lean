-- Prove2me | Theorems.hex_22.hex_a8.Thm_ApollonianDescartesCaseyGeometry_all_d_soddy_gosset_cleared_involution
-- name    : ApollonianDescartesCaseyGeometry.all_d_soddy_gosset_cleared_involution
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:10:00.785505+00:00
-- url     : https://prove2.me/theorems/22a8d13f-9de9-5341-8a16-7f0421382b10
-- title:
--   All d soddy gosset cleared involution: **Theorem 4** (`all_d_soddy_gosset_cleared_involution`):
-- statement:
--   **Theorem 4** (`all_d_soddy_gosset_cleared_involution`):
--       Universal all-dimension (`d : Int`), all-size (`N : Nat`) Soddy-Gosset quadratic form
--       invariance under the cleared rational Vieta involution `b_*' = (2*S - (d-1)*b_*) / (d-1)`:
--       writing `S = ∑_{i=1}^N b_i`, `S₂ = ∑_{i=1}^N b_i^2`, and `b_*_num = 2*S - (d-1)*b_*`,
--       `d*((d-1)^2*S₂ + b_*_num^2) - ((d-1)*S + b_*_num)^2 = (d-1)^2 * (d*(S₂ + b_*^2) - (S + b_*)^2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.all_d_soddy_gosset_cleared_involution` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L171-L183

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.all_d_soddy_gosset_cleared_involution (b : Nat → Int) (bn d : Int) (N : Nat) :
    let S := sum1 b N;
    let S2 := sum1 (fun i => b i ^ 2) N;
    let bnp := 2 * S - (d - 1) * bn;
    d * ((d - 1) ^ 2 * S2 + bnp ^ 2) - ((d - 1) * S + bnp) ^ 2
      = (d - 1) ^ 2 * (d * (S2 + bn ^ 2) - (S + bn) ^ 2) := by sorry
