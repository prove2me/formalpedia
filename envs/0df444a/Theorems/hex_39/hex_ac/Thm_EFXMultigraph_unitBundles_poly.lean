-- Prove2me | Theorems.hex_39.hex_ac.Thm_EFXMultigraph_unitBundles_poly
-- name    : EFXMultigraph.unitBundles_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:38:12.591775+00:00
-- url     : https://prove2.me/theorems/39aca24f-6fb4-590e-b099-955d105a31c7
-- title:
--   Unit bundles for all pairs are computable in polynomial time
-- statement:
--   For every multigraph instance with $n$ agents, $m$ goods and cancelable valuations, there is a single value-oracle algorithm, receiving only the multigraph, that computes for every ordered pair of agents $(i,j)$ a partition $E_{i,j} = a_{i,j} \sqcup b_{i,j}$ such that all the conditions of Definition 2.2 hold: both $a_{i,j}$ and $b_{i,j}$ are EFX-feasible for agent $j$, $a_{i,j} \succeq_i b_{i,j}$, and
--   $$v_i(a_{i,j}) \ge \max\bigl(v_i(a_{j,i}), v_i(b_{j,i})\bigr) \ge \min\bigl(v_i(a_{j,i}), v_i(b_{j,i})\bigr) \ge v_i(b_{i,j}).$$
--   The algorithm makes at most $p(n+m)$ value queries for a fixed polynomial $p$.
--
--   It runs Algorithm 5 on every pair of agents; correctness is Corollary A.7 and the running time is Corollary A.11. This is the preprocessing step in the proof of Theorem 3.4.
--
--   **Formalization Note** The output is the pair of tables $(a, b)$; the statement asserts that some `UnitBundles I` has exactly these tables.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Definition 2.2 (pp. 7–8), Algorithm 5 (p. 31), Corollary A.7 (p. 31), Corollary A.11 (p. 34); Theorem 3.4 (p. 11)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem unitBundles_poly :
    ∃ (UB : ∀ n m : ℕ, Multigraph n m →
        OracleProg n m ((Fin n → Fin n → Finset (Fin m)) × (Fin n → Fin n → Finset (Fin m))))
      (p : Polynomial ℕ),
      ∀ (n m : ℕ) (I : MultigraphInstance n m), I.Cancelable →
        (∃ U : UnitBundles I, U.a = ((UB n m I.graph).eval I.v).1 ∧
          U.b = ((UB n m I.graph).eval I.v).2) ∧
        (UB n m I.graph).queries I.v ≤ p.eval (n + m) := by sorry

end EFXMultigraph
