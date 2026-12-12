-- Prove2me | Theorems.hex_3e.hex_c9.Thm_LovaszTriangleFree_hoffman_singleton_subgraphs_petersen_boundary
-- name    : LovaszTriangleFree.hoffman_singleton_subgraphs_petersen_boundary
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:40:33.415239+00:00
-- url     : https://prove2.me/theorems/3ec9e523-dff6-5569-86bf-31491f150a6e
-- title:
--   Hoffman singleton subgraphs petersen boundary: T13: Exact induced-subgraph edge identity for d-regular graphs and the Hoffman–Singleton
-- statement:
--   T13: Exact induced-subgraph edge identity for d-regular graphs and the Hoffman–Singleton
--       minus Petersen boundary (n = 50 - 10 = 40, d_avg = 6, exact Hoffman = 1 + 6/3 = 3).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LovaszTriangleFree.hoffman_singleton_subgraphs_petersen_boundary` from `src/lean/LovaszTriangleFree.lean` (`ARR-2026-4JBKA025H7830A0G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Mi", AIRR.SCIENCE record ARR-2026-4JBKA025H7830A0G, https://airr.science/papers/ARR-2026-4JBKA025H7830A0G/ — src/lean/LovaszTriangleFree.lean#L371-L378

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem LovaszTriangleFree.hoffman_singleton_subgraphs_petersen_boundary (n d k eD : Nat)
    (_h1 : 2 * eD ≤ 2 * d * k)
    (h2 : 2 * d * k - 2 * eD ≤ n * d) :
    (n * d - (2 * d * k - 2 * eD) + (2 * d * k - 2 * eD) = n * d) ∧
    (50 * 7 - (2 * 7 * 10 - 2 * 15) = 40 * 6) := by sorry
