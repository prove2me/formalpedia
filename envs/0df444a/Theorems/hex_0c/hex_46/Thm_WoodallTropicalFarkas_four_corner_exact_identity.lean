-- Prove2me | Theorems.hex_0c.hex_46.Thm_WoodallTropicalFarkas_four_corner_exact_identity
-- name    : WoodallTropicalFarkas.four_corner_exact_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:45:18.980516+00:00
-- url     : https://prove2.me/theorems/0c463e2e-8c02-54b3-88c2-fe172c3c4a73
-- title:
--   Four corner exact identity: Theorem 10 (Exact 5-Term Integer Identity for 4-Corner Binary Tropical Farkas at tau = 3):
-- statement:
--   Theorem 10 (Exact 5-Term Integer Identity for 4-Corner Binary Tropical Farkas at tau = 3):
--       5 * Phi = Md(01,1) + Md(02,0) + 2*Md(013,1) + 2*Md(023,0) + Md(123,2) - 2*rho
--                 + (explicit nonnegative integer slack).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.four_corner_exact_identity` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L150-L180

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.four_corner_exact_identity
    (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : Int)
    (n0 n1 n2 n3 : Int)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 c30 c31 c32 : Int)
    (b0 b1 b2 b3 rho : Int)
    (hc0 : c00 + c10 + c20 + c30 = rho)
    (hc1 : c01 + c11 + c21 + c31 = rho)
    (hc2 : c02 + c12 + c22 + c32 = rho)
    (hs0 : m00 + m01 + m02 + m03 = 3 * n0 + 4 * (c00 + c01 + c02))
    (hs1 : m10 + m11 + m12 + m13 = 3 * n1 + 4 * (c10 + c11 + c12))
    (hs2 : m20 + m21 + m22 + m23 = 3 * n2 + 4 * (c20 + c21 + c22))
    (hs3 : m30 + m31 + m32 + m33 = 3 * n3 + 4 * (c30 + c31 + c32))
    (ht0 : m00 + m10 + m20 + m30 = 3 * b0)
    (ht1 : m01 + m11 + m21 + m31 = 3 * b1)
    (ht2 : m02 + m12 + m22 + m32 = 3 * b2)
    (ht3 : m03 + m13 + m23 + m33 = 3 * b3) :
    5 * phi4 m10 m12 m20 m21 m30 m31 m32 n1 n2 n3
             c10 c11 c12 c20 c21 c22 c30 c31 c32 b1 b2 b3 =
    md4_01_c1 m20 m21 m30 m31 n0 n1 c00 c01 c02 c10 c11 c12 b0 b1
    + md4_02_c0 m10 m12 m30 m32 n0 n2 c00 c01 c02 c20 c21 c22 b0 b2
    + 2 * md4_013_c1 m20 m21 m23 n0 n1 n3 c00 c01 c02 c10 c11 c12 c30 c31 c32 b0 b1 b3
    + 2 * md4_023_c0 m10 m12 m13 n0 n2 n3 c00 c01 c02 c20 c21 c22 c30 c31 c32 b0 b2 b3
    + md4_123_c2 m01 m02 m03 n1 n2 n3 c10 c11 c12 c20 c21 c22 c30 c31 c32 b1 b2 b3
    - 2 * rho
    + (2 * m03 + m10 + 2 * m12 + m20 + 2 * m21 + 2 * m31 + 2 * m32
       + c00 + c01 + 2 * c11 + 2 * c20 + 2 * c32) := by sorry
