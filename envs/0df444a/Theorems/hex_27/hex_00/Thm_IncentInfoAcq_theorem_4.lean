-- Prove2me | Theorems.hex_27.hex_00.Thm_IncentInfoAcq_theorem_4
-- name    : IncentInfoAcq.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:01.067874+00:00
-- url     : https://prove2.me/theorems/270060a3-48c5-51b1-b3cb-c6138924850c
-- title:
--   Theorem 4 — implementability iff $\bar\lambda c'(\bar\lambda)\le\max H$; optimal cutoff $z_{\bar\lambda}/\bar\lambda$ and $C(\bar\lambda)=G(z_{\bar\lambda})$
-- statement:
--   Suppose $\varphi$ satisfies increasing elasticity below 1 and $c \in \mathcal C$. A target $\bar\lambda \ge 0$ is implementable if and only if
--   $$\bar\lambda\, c'(\bar\lambda) \le \max_{z \ge 0} H(z), \qquad H(z) = 2z\varphi(z) \quad (9),$$
--   and the maximum is attained. When this condition holds, $z_{\bar\lambda} = \min\{z \ge 0 \mid H(z) = \bar\lambda c'(\bar\lambda)\}$ exists, the cutoff $d^*(\bar\lambda) = z_{\bar\lambda}/\bar\lambda$ is optimal for $\bar\lambda$, and the minimum expected transfer is $C(\bar\lambda) = G(z_{\bar\lambda})$ with $G(z) = 2\Phi(z) - 1$ (10).
--
--   Differences from the source:
--   - encoding: max_{z≥0} H(z) → ∃ zm ≥ 0 maximizing H on [0, ∞); reason: the maximum is attained (proof Step 1, pp. 58–59); no sSup
--   - encoding: z_λ̄ = inf{z ≥ 0 | H(z) = λ̄c′(λ̄)} (8) → z_λ̄ is the least element of that set (attained); reason: the proof shows the set has a least element when (9) holds (p. 60)
--   - encoding: d*(λ̄) = z_λ̄/λ̄ → cutoff (z / λ̄), with Lean's 0/0 = 0 at λ̄ = 0; reason: the proof's convention: when λ̄c′(λ̄) = 0 the formulas hold with z_λ̄ = d*(λ̄) = 0 (p. 58)
--   - encoding: c′(λ̄) → derivWithin c [0, ∞) λ̄; reason: c is C¹ on [0, ∞); the one-sided derivative at 0, the derivative elsewhere
--   - encoding: C(λ̄), the infimum in (5), +∞ if not implementable → minExpectedTransfer in EReal; reason: the empty infimum is +∞ in EReal
--   - encoding: C = {c ∈ C¹([0, ∞)) : c(0) = 0, c nondecreasing and convex} (Assumption 1) → CostClassC c: ContDiffOn ℝ 1 c [0, ∞), c 0 = 0, MonotoneOn and ConvexOn on [0, ∞); reason: c : ℝ → ℝ used on [0, ∞) only; C¹ on the closed half-line is one-sided at 0
--   - encoding: optimal for a target λ̄: solves the relaxed problem (5) and induces truthful reporting (p. 26) → IsOptimalForTarget: feasible for (5) (admissible, λ̄ ∈ argmax_{µ ≥ 0} E(µ; t) − c(µ), IR), least E(λ̄; ·) among feasible transfers, zero report displacement optimal at λ̄; reason: IC in (5) is membership in the argmax (footnote 24); 'optimal' requires attaining the infimum C(λ̄)
--   - encoding: E(λ; t) = max_a ∫ t(θ′ − a) φ(θ′; s, λ) dθ′, E(0; t) = 0 (p. 10, footnote 12) → E ϕ λ t: supremum over report displacements b = a − s of ∫ t(x − b) φ(x; 0, λ) dx (a set in [0, 1]), 0 for λ ≤ 0; reason: the value does not depend on s (footnote 14) and the maximum is attained (Lemma 5), so it is the supremum
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Theorem 4, §6.1, p. 29; proof pp. 58–61

import Mathlib
import Definitions.hex_97.hex_66.Def_IncentInfoAcq_Implementation
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

namespace IncentInfoAcq

/-- **Theorem 4** (arXiv:2410.13978v5, §6.1, p. 29; proof pp. 58–61). Suppose that `ϕ` satisfies
increasing elasticity below 1. For any cost function `c ∈ C`, a target `λ̄` is implementable if and
only if `λ̄ c′(λ̄) ≤ max_{z ≥ 0} H(z)` (9). When this condition holds, the optimal cutoff and the
minimum expected transfer are `d*(λ̄) = z_λ̄/λ̄` and `C(λ̄) = G(z_λ̄)` (10), where
`z_λ̄ = inf{z ≥ 0 | H(z) = λ̄ c′(λ̄)}` (8), `G(z) = 2Φ(z) − 1`, `H(z) = 2zϕ(z)` (7).

**Formalization Note** `max H` is attained (stated), `z_λ̄` is attained (the least element), and
`C(λ̄)` is the `EReal` infimum of problem (5). `c′(λ̄)` is the derivative within `[0, ∞)` (one-sided
at `0`). At `λ̄ = 0`, `z_λ̄ = 0` and `z_λ̄/λ̄` is `0` (Lean's `0/0 = 0`), the proof's convention
`d*(λ̄) = 0` (p. 58). -/
theorem theorem_4 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (hIEB : IncreasingElasticityBelow ϕ)
    (c : ℝ → ℝ) (hc : CostClassC c) (lbar : ℝ) (hl : 0 ≤ lbar) :
    ∃ zm : ℝ, 0 ≤ zm ∧ (∀ z, 0 ≤ z → Hfun ϕ z ≤ Hfun ϕ zm) ∧
      (Implementable ϕ c lbar ↔ lbar * derivWithin c (Set.Ici 0) lbar ≤ Hfun ϕ zm) ∧
      (Implementable ϕ c lbar →
        ∃ z : ℝ, IsLeast {z | 0 ≤ z ∧ Hfun ϕ z = lbar * derivWithin c (Set.Ici 0) lbar} z ∧
          IsOptimalForTarget ϕ c lbar (cutoff (z / lbar)) ∧
          minExpectedTransfer ϕ c lbar = ((Gfun ϕ z : ℝ) : EReal)) := by sorry

end IncentInfoAcq
