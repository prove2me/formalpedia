-- Prove2me | Theorems.hex_1e.hex_60.Thm_ValiantHierarchyCore_det2_mul
-- name    : ValiantHierarchyCore.det2_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T16:51:55.029559+00:00
-- url     : https://prove2.me/theorems/1e60591d-f536-5352-a6c9-fdfade636815
-- title:
--   Det2 mul: Theorem 1 (Universal 2x2 Determinant Multiplicativity over Z):
-- statement:
--   Theorem 1 (Universal 2x2 Determinant Multiplicativity over Z):
--       For ALL integer 2x2 matrices M, N: det2(M * N) = det2(M) * det2(N).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ValiantHierarchyCore.det2_mul` from `lean/ValiantHierarchyCore.lean` (`ARR-2026-0RD4KBMT418VAS9J`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Graph State-Sum, Isoperimetric, and Dyadic-Placement Certificates for Separating Valiant's Algebraic Hierarchy", AIRR.SCIENCE record ARR-2026-0RD4KBMT418VAS9J, https://airr.science/papers/ARR-2026-0RD4KBMT418VAS9J/ (DOI: 10.5281/zenodo.24648121) â€” lean/ValiantHierarchyCore.lean#L25-L83

import Definitions.hex_cd.hex_ec.Def_ValiantHierarchyCore_8VAS9J

open ValiantHierarchyCore

theorem ValiantHierarchyCore.det2_mul (M N : Mat2) : det2 (mul2 M N) = det2 M * det2 N := by sorry
