-- Prove2me | Theorems.hex_0a.hex_99.Thm_LovaszTriangleFree_binary_kloosterman_exceeds_three_for_k_ge_2
-- name    : LovaszTriangleFree.binary_kloosterman_exceeds_three_for_k_ge_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:40:03.752703+00:00
-- url     : https://prove2.me/theorems/0a9982f5-35d7-5080-bbc6-6a8c5ec77d1d
-- title:
--   Binary kloosterman exceeds three for k ge 2: T8: Unconditional > 3 threshold for the infinite binary family U(16^k) for every k ≥ 2
-- statement:
--   T8: Unconditional > 3 threshold for the infinite binary family U(16^k) for every k ≥ 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LovaszTriangleFree.binary_kloosterman_exceeds_three_for_k_ge_2` from `src/lean/LovaszTriangleFree.lean` (`ARR-2026-4JBKA025H7830A0G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Mi", AIRR.SCIENCE record ARR-2026-4JBKA025H7830A0G, https://airr.science/papers/ARR-2026-4JBKA025H7830A0G/ — src/lean/LovaszTriangleFree.lean#L289-L299

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem LovaszTriangleFree.binary_kloosterman_exceeds_three_for_k_ge_2 (k : Nat) (hk : 2 ≤ k) :
    3 * (2 ^ (k + 1) - 1) < 2 ^ k * (2 ^ k + 2) := by sorry
