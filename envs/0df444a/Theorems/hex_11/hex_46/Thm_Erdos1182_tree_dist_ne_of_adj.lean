-- Prove2me | Theorems.hex_11.hex_46.Thm_Erdos1182_tree_dist_ne_of_adj
-- name    : Erdos1182.tree_dist_ne_of_adj
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:56:50.738133+00:00
-- url     : https://prove2.me/theorems/114666ab-2c9d-5277-9f3b-00896073c430
-- title:
--   In a tree, adjacent vertices have different distances from any root
-- statement:
--   In a tree, adjacent vertices have different distances from any root.
--
--   _Role:_ part of the partial results on Erdős Problem 1182 (erdosproblems.com/1182) on Ramsey-good sparse graphs: R(K₃, G) ≥ 2n − 1, Chvátal's theorem that trees are good, and bounds on F(n). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem1182/Erdos1182/Basic.lean#L229-L243

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182
variable {V : Type*} {T : SimpleGraph V}

theorem Erdos1182.tree_dist_ne_of_adj (hT : T.IsTree) (r : V) {u v : V} (huv : T.Adj u v) :
    T.dist r u ≠ T.dist r v := by sorry
