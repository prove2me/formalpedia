-- Prove2me | Theorems.hex_19.hex_b9.Thm_ConstructiveBundling_proposition_10
-- name    : ConstructiveBundling.proposition_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:34:07.627562+00:00
-- url     : https://prove2.me/theorems/19b9cca3-70f4-5db7-8e52-978c35cdd8a8
-- title:
--   Proposition 10 — partial converse: $\{b^*\}$ minimal optimal forces nondecreasing value ratios (without (S2))
-- statement:
--   Let $f$ be a continuous positive density on $T$ with (S1), and suppose $\varphi$ satisfies Assumptions 1, 4 and 5. If $\{b^*\}$ is a minimal optimal menu of (MP), then $v(b,t)/v(b^*,t)$ is nondecreasing in $t$ for every $b$. (The value function is $C^1$ with $v(\emptyset, \cdot) = 0$; (S2) is not assumed.)
--
--   Differences from the source:
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: measurable mechanisms (a, p) : T → ∆(B) × ℝ → measurable a, p on ℝ with a(t) ∈ ∆(B) for t ∈ T; reason: values outside T play no role; every mechanism on T extends
--   - reading: Assumption 5 with ϕ_t(b1, t) ≤ ϕ_t(b2, t) → ϕ(b1, ·) − ϕ(b2, ·) nonincreasing on T; reason: the paper's own "i.e." restatement; no differentiability of ϕ needed
--   - generalization: standing assumption (S2) in force → (S2) dropped; density, C¹ values, v(∅, ·) = 0 and (S1) kept; reason: under (S2) every optimal menu of (UE) contains ∅, so by Theorem 1 no minimal optimal menu of (MP) is {b*} and the printed statement is vacuous; Assumption 4 makes v(b, ·) increasing, which replaces (S2) for (IR) (footnote 23). The Lean statement specializes to the printed one
--   - generalization: "the minimal optimal menu of (MP) is {b*}" → {b*} is a minimal optimal menu of (MP); reason: uniqueness of the minimal optimal menu is not assumed; this covers the printed hypothesis
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Proposition 10, OA p. 10, PDF p. 56

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism

namespace ConstructiveBundling

/-- **Proposition 10** (arXiv:2502.07863v4, Proposition 10, OA p. 10; generalized). If `{b*}` is a minimal
optimal menu of (MP) for a distribution under which `ϕ` satisfies Assumptions 1, 4 and 5, then
`v(b, t)/v(b*, t)` is nondecreasing in `t` for all `b`.

**Formalization Note** The standing assumption (S2) is dropped: under (S2) every optimal menu of (UE)
contains `∅`, so no minimal optimal menu is `{b*}` and the printed statement is vacuous; under
Assumption 4, `v(b, ·)` is increasing, which replaces (S2) for (IR) (footnote 23). The other standing
assumptions (density, `C¹` values with `v(∅, ·) = 0`, (S1)) are kept. -/
theorem proposition_10 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hf : IsTypeDensity tlo thi f) (hv : IsValuation tlo thi v)
    (hS1 : DistinctVirtualValues tlo thi f v) (hA1 : Assumption1 tlo thi f v)
    (hA4 : Assumption4 tlo thi f v) (hA5 : Assumption5 tlo thi f v)
    (hmin : IsMinimalOptimalMenuMP tlo thi f v {Finset.univ}) :
    ∀ b : Bundle n, MonotoneOn (fun t => v b t / v Finset.univ t) (typeSpace tlo thi) := by sorry

end ConstructiveBundling
