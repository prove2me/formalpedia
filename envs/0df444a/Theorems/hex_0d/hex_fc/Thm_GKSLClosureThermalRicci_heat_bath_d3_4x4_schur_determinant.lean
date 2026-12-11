-- Prove2me | Theorems.hex_0d.hex_fc.Thm_GKSLClosureThermalRicci_heat_bath_d3_4x4_schur_determinant
-- name    : GKSLClosureThermalRicci.heat_bath_d3_4x4_schur_determinant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:01:39.334814+00:00
-- url     : https://prove2.me/theorems/0dfc9b6f-ed17-5e40-b1ed-e66766ad654a
-- title:
--   Heat bath d3 4x4 schur determinant (ARR-2026-6SB2173Z9888AVC0)
-- statement:
--   Formalized theorem `GKSLClosureThermalRicci.heat_bath_d3_4x4_schur_determinant` from **Universal Non-Hermitian GKSL Commutator-Closure Criterion, Coherent Hamiltonian Healing, Exact Bohr-RWA Invariance, Thermal Spin-j Curvature, and the Davies Thermal Sign-Change & Connectivity Paradox** (`ARR-2026-6SB2173Z9888AVC0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GKSLClosureThermalRicci.lean` (`ARR-2026-6SB2173Z9888AVC0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Hermitian GKSL Commutator-Closure Criterion, Coherent Hamiltonian Healing, Exact Bohr-RWA Invariance, Thermal Spin-j Curvature, and the Davies The", AIRR.SCIENCE record ARR-2026-6SB2173Z9888AVC0, https://airr.science/papers/ARR-2026-6SB2173Z9888AVC0/ — lean/GKSLClosureThermalRicci.lean#L323-L396

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem GKSLClosureThermalRicci.heat_bath_d3_4x4_schur_determinant (p0 p1 p2 k : Int) :
    let m00 := 2 * p0 * p1 + p0 * p2 + p1 * p2
    let m01 := p0 * p1 + p0 * p2
    let m02 := 2 * p0 * p1
    let m03 := 2 * p0 * p2
    let m11 := p0 * p1 + 2 * p0 * p2 + p1 * p2
    let m22 := 3 * p0 * p1 + p1 * p1 + 3 * p1 * p2 - 2 * k * p1
    let m23 := -2 * p1 * p2
    let m33 := 3 * p0 * p2 + 3 * p1 * p2 + p2 * p2 - 2 * k * p2
    (m00 * m11 - m01 * m01 = D_hb p0 p1 p2) ∧
    (det4 m00 m01 m02 m03
          m01 m11 m02 m03
          m02 m02 m22 m23
          m03 m03 m23 m33
     = p1 * p2 * (3 * (p0 + p1 + p2) - 2 * k) * (N_hb p0 p1 p2 - 2 * k * D_hb p0 p1 p2)) := by sorry
