-- Prove2me | Theorems.hex_23.hex_e9.Thm_SparseWinLose_theorem_2_weak
-- name    : SparseWinLose.theorem_2_weak
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:21:59.481508+00:00
-- url     : https://prove2.me/theorems/23e96a1f-89cb-571d-9579-eac1810e3897
-- title:
--   $\varepsilon$-ReBimatrix$(m)$ is PPAD-hard for $\varepsilon\le 1/(240m)$
-- statement:
--   A weaker form of Theorem 2 of the paper. Let $\varepsilon:\mathbb N\to\mathbb R$ satisfy
--
--   $$
--   \varepsilon(m)\le\frac{1}{240\,m}\qquad\text{for every } m\ge1 .
--   $$
--
--   Then the $\varepsilon$-ReBimatrix$(m)$ problem (find an $\varepsilon(m)$-WSNE of an $m\times m$ game of Definition 5.2) is PPAD-hard: every problem in PPAD reduces to it in polynomial time.
--
--   Theorem 2 states PPAD-hardness for every $\varepsilon<1/(48m)$; this statement covers the range $\varepsilon\le 1/(240m)$. It is the hardness of ReBimatrix used in the proof of Theorem 6, obtained along the platform's route End-of-Line $\to$ threshold games $\to$ ReBimatrix. The route goes through the PPAD-hard threshold problem with degrees at most two and $\kappa=1/12$, rather than through RePolymatrix (Theorem 1).
--
--   **Formalization Note** `CEPolytopeHard.PPADHard` is the public PPAD-hardness predicate; `ReBimatrix ε` is the search problem of `Definitions.Def_SparseWinLose_SearchProblems`. No positivity of $\varepsilon$ is assumed: the statement holds for every pointwise bound below $1/(240m)$.
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Definition 5.2 and Theorem 2, p. 11 (PDF 13); route of the proof of Theorem 6, p. 20 (PDF 22)

import Mathlib
import Definitions.hex_5d.hex_08.Def_CEPolytopeHard_PPADHard
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems

set_option autoImplicit false

namespace SparseWinLose

theorem theorem_2_weak (ε : ℕ → ℝ) (hε : ∀ m : ℕ, 1 ≤ m → ε m ≤ 1 / (240 * (m : ℝ))) :
    CEPolytopeHard.PPADHard (ReBimatrix ε) := by sorry

end SparseWinLose
