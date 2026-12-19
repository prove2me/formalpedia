-- Prove2me | Theorems.hex_26.hex_b5.Thm_AirrW2GreedyTreeDist_star4_distRadius_lt_path4
-- name    : AirrW2GreedyTreeDist.star4_distRadius_lt_path4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:26:08.014252+00:00
-- url     : https://prove2.me/theorems/26b592a2-84d8-5fef-9328-f4c281bb7de4
-- title:
--   4-Vertex Separation $\rho(K_{1,3}) < \rho(P_4)$
-- statement:
--   Warm-up: prove the distance spectral radius of the star $K_{1,3}$ is strictly smaller than that of the path $P_4$.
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

theorem AirrW2GreedyTreeDist.star4_distRadius_lt_path4 :
    distRadius (completeTree 4 3) < distRadius (completeTree 4 2) := by sorry
