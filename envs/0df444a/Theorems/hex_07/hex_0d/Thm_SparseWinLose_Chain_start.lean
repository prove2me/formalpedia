-- Prove2me | Theorems.hex_07.hex_0d.Thm_SparseWinLose_Chain_start
-- name    : SparseWinLose.Chain.start
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:02:56.09886+00:00
-- url     : https://prove2.me/theorems/070d2619-e81d-5ee3-a5c0-dfb57bb98184
-- title:
--   Start of the simulation chain
-- statement:
--   For every positive integer $a$, the $\frac{1}{am}$-ReBimatrix$(m)$ problem reduces in polynomial time to finding an $\varepsilon_{a,1}$-WSNE of a game in the class $\mathrm{Gm}(\mathrm{Side}_0,\mathrm{Side}_0)$, where $\varepsilon_{a,1}(N)=1/(aN)$.
--
--   Both problems ask for a well-supported equilibrium of a game in the class of Definition 5.2, and both measure the approximation through the number of actions. So the identity maps on instances and answers give the reduction.
--
--   This is the entry point of the chain of simulations in the proof of Theorem 6.
--
--   **Formalization Note** $\mathrm{ReBimatrix}$ is `SparseWinLose.ReBimatrix`; $\mathrm{GameWSNE}$, $\mathrm{Gm}$, $\mathrm{Side}_0$, $\varepsilon_{a,c}$ (`epsF`) are in `Definitions.Def_SparseWinLose_Chain`.
-- source:
--   The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, proof of Theorem 6 (p. 20, PDF 22)

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems
import Definitions.hex_9f.hex_ba.Def_SparseWinLose_Chain

set_option autoImplicit false

namespace SparseWinLose.Chain

theorem start (a : ℕ) (ha : 0 < a) :
    CardinalMatching.SearchReduces (ReBimatrix (fun m => 1 / ((a : ℝ) * m)))
      (GameWSNE (Gm Side0 Side0) (epsF a 1)) := by sorry

end SparseWinLose.Chain
