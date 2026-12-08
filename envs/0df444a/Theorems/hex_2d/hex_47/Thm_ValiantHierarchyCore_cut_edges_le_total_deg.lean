-- Prove2me | Theorems.hex_2d.hex_47.Thm_ValiantHierarchyCore_cut_edges_le_total_deg
-- name    : ValiantHierarchyCore.cut_edges_le_total_deg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T16:52:36.505488+00:00
-- url     : https://prove2.me/theorems/2d4739c2-d497-550c-85cf-84fe3d43a359
-- title:
--   Cut edges le total deg: Theorem 3 (Universal Cut-Edge vs Total-Degree Isoperimetric Upper Bound):
-- statement:
--   Theorem 3 (Universal Cut-Edge vs Total-Degree Isoperimetric Upper Bound):
--       For EVERY n in Nat, ANY graph Adj : Fin n -> Fin n -> Bool, and ANY cut S : Fin n -> Bool,
--       the total directed cut-edge count never exceeds the sum of all vertex degrees!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ValiantHierarchyCore.cut_edges_le_total_deg` from `lean/ValiantHierarchyCore.lean` (`ARR-2026-0RD4KBMT418VAS9J`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Graph State-Sum, Isoperimetric, and Dyadic-Placement Certificates for Separating Valiant's Algebraic Hierarchy", AIRR.SCIENCE record ARR-2026-0RD4KBMT418VAS9J, https://airr.science/papers/ARR-2026-0RD4KBMT418VAS9J/ (DOI: 10.5281/zenodo.24648121) â€” lean/ValiantHierarchyCore.lean#L120-L131

import Definitions.hex_cd.hex_ec.Def_ValiantHierarchyCore_8VAS9J

open ValiantHierarchyCore

theorem ValiantHierarchyCore.cut_edges_le_total_deg {n : Nat} (Adj : Fin n → Fin n → Bool) (S : Fin n → Bool) :
    sumNat (fun u => sumNat (fun v => cutInd Adj S u v)) ≤
    sumNat (fun u => sumNat (fun v => adjInd Adj u v)) := by sorry
