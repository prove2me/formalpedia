-- Prove2me | Theorems.hex_46.hex_7e.Thm_ConstructiveBundling_proposition_1
-- name    : ConstructiveBundling.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:58.275183+00:00
-- url     : https://prove2.me/theorems/467ec7cc-9c46-5d5d-818a-a7390b21f597
-- title:
--   Proposition 1 — never strict best response iff very weakly dominated
-- statement:
--   Suppose Assumption 2 holds. A bundle $b \in B$ is a never strict best response if and only if $b$ is very weakly dominated (by some $a' \in \Delta(B)$, $a' \ne b$). The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Proposition 1, p. 9, PDF p. 11

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_c8.hex_a1.Def_ConstructiveBundling_Dominance

namespace ConstructiveBundling

/-- **Proposition 1** (arXiv:2502.07863v4, Proposition 1, p. 9). Suppose Assumption 2 holds. `b ∈ B` is a
never strict best response if and only if `b` is very weakly dominated (by some `a′ ∈ ∆(B)`,
`a′ ≠ b`). The standing assumptions of Section 2 are in force. -/
theorem proposition_1 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA2 : Assumption2 tlo thi f v) (b : Bundle n) :
    NeverStrictBestResponse tlo thi f v b ↔ VeryWeaklyDominated tlo thi f v (pointMass b) := by sorry

end ConstructiveBundling
