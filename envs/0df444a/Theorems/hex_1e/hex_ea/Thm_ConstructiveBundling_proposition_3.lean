-- Prove2me | Theorems.hex_1e.hex_ea.Thm_ConstructiveBundling_proposition_3
-- name    : ConstructiveBundling.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:33:47.260835+00:00
-- url     : https://prove2.me/theorems/1eeaf08b-7235-58d4-ab8a-8dee26533082
-- title:
--   Proposition 3 — monotone virtual-value differences give monotone value differences
-- statement:
--   If for any $b, b' \in B$, $\varphi(b,t) - \varphi(b',t)$ is monotonic in $t$, then for any $b, b' \in B$, $v(b,t) - v(b',t)$ is monotonic in $t$. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Proposition 3, p. 13, PDF p. 15

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions

namespace ConstructiveBundling

/-- **Proposition 3** (arXiv:2502.07863v4, Proposition 3, p. 13). If for any `b, b′ ∈ B`,
`ϕ(b, t) − ϕ(b′, t)` is monotonic in `t`, then for any `b, b′ ∈ B`, `v(b, t) − v(b′, t)` is monotonic in
`t` (the direction may depend on the pair). The standing assumptions of Section 2 are in force. -/
theorem proposition_3 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v)
    (h : ∀ b b' : Bundle n, MonotonicOn (fun t => virtualValue tlo thi f v b t - virtualValue tlo thi f v b' t) (typeSpace tlo thi)) :
    ∀ b b' : Bundle n, MonotonicOn (fun t => v b t - v b' t) (typeSpace tlo thi) := by sorry

end ConstructiveBundling
