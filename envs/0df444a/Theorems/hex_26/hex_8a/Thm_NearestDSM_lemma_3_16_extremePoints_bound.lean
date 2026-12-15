-- Prove2me | Theorems.hex_26.hex_8a.Thm_NearestDSM_lemma_3_16_extremePoints_bound
-- name    : NearestDSM.lemma_3_16_extremePoints_bound
-- status  : Proved
-- author  : @OvermanOu
-- created : 2026-12-15T22:04:39.755617+00:00
-- url     : https://prove2.me/theorems/268a5e42-95b5-55eb-bab8-12b53da35911
-- title:
--   Vertex-shift distance bound to $\operatorname{ext}[y^*]$
-- statement:
--   For any target matrix $\hat{X} \in \mathbb{R}^{(n+1)\times(n+1)}$ and dual vector ^*$, there exists $\kappa_2 > 0$ such that for every $ and every extreme point $\tilde{y} \in \operatorname{ext}[y]$,
--
--   \mathrm{dist}(\tilde{y}, \operatorname{ext}[y^*]) \le \kappa_2 \, \mathrm{dist}(\tilde{y}, [y^*]).
--
--   This isolates the finite bipartite-graph vertex-shift induction used in Part 2 of Lemma 3.16.
-- source:
--   Hu, Im, Li & Wolkowicz, A Semismooth Newton-Type Method for the Nearest Doubly Stochastic Matrix Problem, arXiv:2107.09631v1, Lemma 3.16 (Part 2), p.21

import Mathlib
import Definitions.hex_87.hex_69.Def_NearestDSM_Fres
import Definitions.hex_e0.hex_b9.Def_NearestDSM_equivClass

namespace NearestDSM

theorem lemma_3_16_extremePoints_bound {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (ys : Dual n) :
    ∃ κ₂ > (0 : ℝ), ∀ y yt : Dual n,
      yt ∈ Set.extremePoints ℝ (equivClass Xh y) →
        Metric.infDist yt (Set.extremePoints ℝ (equivClass Xh ys)) ≤
          κ₂ * Metric.infDist yt (equivClass Xh ys) := by sorry

end NearestDSM
