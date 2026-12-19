-- Prove2me | Theorems.hex_12.hex_99.Thm_ConstructiveBundling_lemma_1
-- name    : ConstructiveBundling.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:52.434418+00:00
-- url     : https://prove2.me/theorems/129952a3-632c-526d-9c06-24aca0e710da
-- title:
--   Lemma 1 — adjacent bundles have increasing valuation differences
-- statement:
--   Suppose part (ii) of Assumption 1 holds. If $b, b' \in B$ satisfy $\varphi(b, \underline t) < \varphi(b', \underline t)$ and $\varphi(b, \overline t) > \varphi(b', \overline t)$, then $v(b,t) - v(b',t)$ is (weakly) increasing in $t$. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Lemma 1, p. 7, PDF p. 9

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions

namespace ConstructiveBundling

/-- **Lemma 1** (arXiv:2502.07863v4, Lemma 1, p. 7). Suppose part (ii) of Assumption 1 holds. If
`b, b′ ∈ B` satisfy `ϕ(b, t̲) < ϕ(b′, t̲)` and `ϕ(b, t̄) > ϕ(b′, t̄)`, then `v(b, t) − v(b′, t)` is
(weakly) increasing in `t`. The standing assumptions of Section 2 are in force. -/
theorem lemma_1 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v)
    (hA1ii : Assumption1ii tlo thi v) (b b' : Bundle n)
    (hlo : virtualValue tlo thi f v b tlo < virtualValue tlo thi f v b' tlo)
    (hhi : virtualValue tlo thi f v b' thi < virtualValue tlo thi f v b thi) :
    MonotoneOn (fun t => v b t - v b' t) (typeSpace tlo thi) := by sorry

end ConstructiveBundling
