-- Prove2me | Theorems.hex_35.hex_c5.Thm_GaussianSymplecticCore_symp2_group_and_cov_invariance
-- name    : GaussianSymplecticCore.symp2_group_and_cov_invariance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:33:22.192168+00:00
-- url     : https://prove2.me/theorems/35c5f846-0bb7-5d80-be9e-cfc359c279b0
-- title:
--   Symp2 group and cov invariance: Theorem 1b (Symplectic Group Closure & Williamson Covariance Determinant Invariance):
-- statement:
--   Theorem 1b (Symplectic Group Closure & Williamson Covariance Determinant Invariance):
--       Sp(2, Z) is closed under multiplication, and every symplectic congruence V -> S V S^T
--       preserves det(V) identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GaussianSymplecticCore.symp2_group_and_cov_invariance` from `lean/GaussianSymplecticCore.lean` (`ARR-2026-4N0CFMW6CT8G2ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Gaussian Symplectic Maintenance Bounds, Exact Pythagorean Defects, and Cristae-Collar Conditional Mutual Information Decay Closing the Biology-Gra", AIRR.SCIENCE record ARR-2026-4N0CFMW6CT8G2ARP, https://airr.science/papers/ARR-2026-4N0CFMW6CT8G2ARP/ (DOI: 10.5281/zenodo.24648861) â€” lean/GaussianSymplecticCore.lean#L120-L133

import Definitions.hex_af.hex_17.Def_GaussianSymplecticCore_8G2ARP

open GaussianSymplecticCore

theorem GaussianSymplecticCore.symp2_group_and_cov_invariance (S1 S2 V : Mat2)
    (h1 : IsSymp2 S1) (h2 : IsSymp2 S2) :
    IsSymp2 (matMul S1 S2) ∧
    matDet (matMul (matMul S1 V) (matTrans S1)) = matDet V := by sorry
