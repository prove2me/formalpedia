-- Prove2me | Theorems.hex_33.hex_6a.Thm_LovaszTriangleFree_unbounded_hoffman_lovasz_separation_cartesian
-- name    : LovaszTriangleFree.unbounded_hoffman_lovasz_separation_cartesian
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:41:21.481852+00:00
-- url     : https://prove2.me/theorems/336ac489-5e9a-51cd-a25f-0e7478ae30ac
-- title:
--   Unbounded hoffman lovasz separation cartesian: T21: Unbounded Hoffman–Lovász separation theorem via the triangle-free vertex-transitive Cayley
-- statement:
--   T21: Unbounded Hoffman–Lovász separation theorem via the triangle-free vertex-transitive Cayley
--       Cartesian product G_{k,m} = U(16^k) □ K_{m,m} (k ≥ 2, m ≥ 1).
--       Its exact Hoffman bound is 1 + (4^k + 1 + m) / (m + 2^{k+1} - 1) = 2 + (4^k + 2 - 2^{k+1}) / (m + 2^{k+1} - 1),
--       which lies strictly below 2 + 1/r whenever m ≥ r * (4^k + 2), while induced-subgraph monotonicity
--       forces θ(Ḡ_{k,m}) ≥ θ(Ū(16^k)) = 2^k(2^k + 2) / (2^{k+1} - 1) > 2^{k-1} ≥ M simultaneously!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LovaszTriangleFree.unbounded_hoffman_lovasz_separation_cartesian` from `src/lean/LovaszTriangleFree.lean` (`ARR-2026-4JBKA025H7830A0G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Mi", AIRR.SCIENCE record ARR-2026-4JBKA025H7830A0G, https://airr.science/papers/ARR-2026-4JBKA025H7830A0G/ — src/lean/LovaszTriangleFree.lean#L535-L598

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem LovaszTriangleFree.unbounded_hoffman_lovasz_separation_cartesian
    (k m r M : Nat)
    (hk : 2 ≤ k)
    (hm : r * (4 ^ k + 2) ≤ m)
    (hM : M ≤ 2 ^ (k - 1)) :
    let denom := m + (2 ^ (k + 1) - 1)
    let deg := 4 ^ k + 1 + m
    (denom + deg = 2 * denom + (4 ^ k + 2 - 2 ^ (k + 1))) ∧
    (r * (denom + deg) < (2 * r + 1) * denom) ∧
    (M * (2 ^ (k + 1) - 1) < 2 ^ k * (2 ^ k + 2)) := by sorry
