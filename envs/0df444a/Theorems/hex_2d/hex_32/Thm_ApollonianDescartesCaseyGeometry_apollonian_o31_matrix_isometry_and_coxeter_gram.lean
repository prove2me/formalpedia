-- Prove2me | Theorems.hex_2d.hex_32.Thm_ApollonianDescartesCaseyGeometry_apollonian_o31_matrix_isometry_and_coxeter_gram
-- name    : ApollonianDescartesCaseyGeometry.apollonian_o31_matrix_isometry_and_coxeter_gram
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:10:13.375042+00:00
-- url     : https://prove2.me/theorems/2d32ef0e-c4d1-5033-9160-3c8b07449238
-- title:
--   Apollonian o31 matrix isometry and coxeter gram: **Theorem 6** (`apollonian_o31_matrix_isometry_and_coxeter_gram`):
-- statement:
--   **Theorem 6** (`apollonian_o31_matrix_isometry_and_coxeter_gram`):
--       (i) Exact `O(Q_D; Z)` matrix and bilinear isometry for the Descartes quadratic matrix
--           `Q_D = 2*I₄ - J₄`: `Q_D^2 = 4*I₄` on every 4-vector `v`, and all four Apollonian
--           generators `S₁, S₂, S₃, S₄` preserve BOTH the quadratic form `descartesQ2` AND the
--           full symmetric bilinear form `B_QD(u, v) = uᵀ Q_D v = 2*⟨u, v⟩ - (∑u)(∑v)` for all
--           `u, v ∈ Z⁴` (certifying `S_kᵀ Q_D S_k = Q_D` directly without polarization);
--       (ii) Universal all-`N` Coxeter-Wilker Gram operator inverse: for `N : Nat` and any `x : Nat → Int`,
--            defining `(G x)_i = 2*x_i - ∑_{j=1}^N x_j` and `(G_adj y)_i = (N-2)*y_i - ∑_{j=1}^N y_j`,
--            both compositions `(G_adj (G x))_i` and `(G (G_adj x))_i` equal `2*(N-2)*x_i` identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.apollonian_o31_matrix_isometry_and_coxeter_gram` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L274-L324

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.apollonian_o31_matrix_isometry_and_coxeter_gram
    (u1 u2 u3 u4 v1 v2 v3 v4 : Int) (x : Nat → Int) (N i : Nat) :
    let qv1 := v1 - v2 - v3 - v4;
    let qv2 := -v1 + v2 - v3 - v4;
    let qv3 := -v1 - v2 + v3 - v4;
    let qv4 := -v1 - v2 - v3 + v4;
    let bQD := fun a1 a2 a3 a4 b1 b2 b3 b4 : Int =>
      2 * (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) - (a1 + a2 + a3 + a4) * (b1 + b2 + b3 + b4);
    (qv1 - qv2 - qv3 - qv4 = 4 * v1 ∧
     -qv1 + qv2 - qv3 - qv4 = 4 * v2 ∧
     -qv1 - qv2 + qv3 - qv4 = 4 * v3 ∧
     -qv1 - qv2 - qv3 + qv4 = 4 * v4) ∧
    (bQD (2 * (u2 + u3 + u4) - u1) u2 u3 u4 (2 * (v2 + v3 + v4) - v1) v2 v3 v4 = bQD u1 u2 u3 u4 v1 v2 v3 v4 ∧
     bQD u1 (2 * (u1 + u3 + u4) - u2) u3 u4 v1 (2 * (v1 + v3 + v4) - v2) v3 v4 = bQD u1 u2 u3 u4 v1 v2 v3 v4 ∧
     bQD u1 u2 (2 * (u1 + u2 + u4) - u3) u4 v1 v2 (2 * (v1 + v2 + v4) - v3) v4 = bQD u1 u2 u3 u4 v1 v2 v3 v4 ∧
     bQD u1 u2 u3 (2 * (u1 + u2 + u3) - u4) v1 v2 v3 (2 * (v1 + v2 + v3) - v4) = bQD u1 u2 u3 u4 v1 v2 v3 v4) ∧
    (descartesQ2 (2 * (v2 + v3 + v4) - v1) v2 v3 v4 = descartesQ2 v1 v2 v3 v4 ∧
     descartesQ2 v1 (2 * (v1 + v3 + v4) - v2) v3 v4 = descartesQ2 v1 v2 v3 v4 ∧
     descartesQ2 v1 v2 (2 * (v1 + v2 + v4) - v3) v4 = descartesQ2 v1 v2 v3 v4 ∧
     descartesQ2 v1 v2 v3 (2 * (v1 + v2 + v3) - v4) = descartesQ2 v1 v2 v3 v4) ∧
    (let G := fun (u : Nat → Int) (k : Nat) => 2 * u k - sum1 u N;
     let Gadj := fun (u : Nat → Int) (k : Nat) => ((N : Int) - 2) * u k - sum1 u N;
     Gadj (G x) i = 2 * ((N : Int) - 2) * x i ∧
     G (Gadj x) i = 2 * ((N : Int) - 2) * x i) := by sorry
