-- Prove2me | Theorems.hex_03.hex_10.Thm_ConstructiveBundling_corollary_2
-- name    : ConstructiveBundling.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:42.17069+00:00
-- url     : https://prove2.me/theorems/0310716e-f462-5cd7-ac56-04b78f2fd44d
-- title:
--   Corollary 2 — a strict best response exists under SCD⋆
-- statement:
--   Suppose Assumption 2 holds. There exists $b \in B$ that is a strict best response: for some $t \in T$, $\varphi(b,t) > \max_{b' \ne b} \varphi(b',t)$. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force. (S1) is used essentially.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Corollary 2, OA p. 4, PDF p. 50

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_c8.hex_a1.Def_ConstructiveBundling_Dominance

namespace ConstructiveBundling

/-- **Corollary 2** (arXiv:2502.07863v4, Corollary 2, OA p. 4). Suppose Assumption 2 holds. There exists
`b ∈ B` that is a strict best response: for some `t ∈ T`, `ϕ(b, t) > max_{b′ ≠ b} ϕ(b′, t)`. The
standing assumptions of Section 2, in particular (S1), are in force. -/
theorem corollary_2 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA2 : Assumption2 tlo thi f v) :
    ∃ b : Bundle n, StrictBestResponse tlo thi f v b := by sorry

end ConstructiveBundling
