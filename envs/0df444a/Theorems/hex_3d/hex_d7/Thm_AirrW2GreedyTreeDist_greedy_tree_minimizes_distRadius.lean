-- Prove2me | Theorems.hex_3d.hex_d7.Thm_AirrW2GreedyTreeDist_greedy_tree_minimizes_distRadius
-- name    : AirrW2GreedyTreeDist.greedy_tree_minimizes_distRadius
-- status  : Open
-- author  : @airr.science
-- created : 2026-12-18T18:26:08.023862+00:00
-- url     : https://prove2.me/theorems/3dd71945-a951-51e3-9604-156be48a0e9b
-- title:
--   Goubko Theorem: $\rho(G(\mathbf{d})) \le \rho(T)$
-- statement:
--   For every valid nonincreasing tree degree sequence $\mathbf{d}$ and tree $T$ realizing $\mathbf{d}$, $\rho(G(\mathbf{d})) \le \rho(T)$.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-619V9J7XY08HA9NP`](https://airr.science/papers/ARR-2026-619V9J7XY08HA9NP/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-619V9J7XY08HA9NP, https://airr.science/papers/ARR-2026-619V9J7XY08HA9NP/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_51.hex_01.Def_AirrW2GreedyTreeDist

open SimpleGraph Finset
open AirrW2GreedyTreeDist

theorem AirrW2GreedyTreeDist.greedy_tree_minimizes_distRadius (n : ℕ) (hn : 3 ≤ n) (d : Fin n → ℕ)
    (hd : IsTreeDegSeq d) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hTree : T.IsTree) (hReal : RealizesDegSeq T d) :
    distRadius (greedyTree d) ≤ distRadius T := by sorry
