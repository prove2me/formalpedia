-- Prove2me | Theorems.hex_42.hex_53.Thm_HumanAIProd_proposition_4_2
-- name    : HumanAIProd.proposition_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:05.280426+00:00
-- url     : https://prove2.me/theorems/4253c981-698d-5955-931e-846293eb8bf1
-- title:
--   Proposition 4.2 — under unreliable AI the productivity ratio p⋆(s, a_h, q)/p⋆(s, a_ℓ, q) can be arbitrarily small
-- statement:
--   For every $\varepsilon>0$ there exist a concave production function $p$ (Section 2 class), a linear cost $c(e)=\gamma e$ with $\gamma>0$, a skill level $s\ge0$ and a reliability $q\in(0,1)$ such that, with $h(s,a)=s+a$, $\inf_{a_\ell<a_h}p^\star(s,a_h,q)/p^\star(s,a_\ell,q)\le\varepsilon$. Equivalently, there are AI levels $0\le a_\ell<a_h$ with $p^\star(s,a_\ell,q)>0$ and $p^\star(s,a_h,q)\le\varepsilon\,p^\star(s,a_\ell,q)$.
--
--   Differences from the source:
--   - reading: 'concave production function' in an existential statement → the Section 2 class (nonnegative, weakly increasing, concave, twice differentiable, limsup p(x)/x < γ); reason: footnote 6 states the result for a twice differentiable function; the piecewise linear witness of the proof is smoothed
--   - encoding: inf over a_ℓ < a_h of the productivity ratio is ≤ ε → a witnessing pair 0 ≤ a_ℓ < a_h with positive productivity at a_ℓ and productivity at a_h ≤ ε · productivity at a_ℓ; reason: for a statement quantified over every ε > 0 the two are equivalent (apply the witness form with ε/2); the positivity guard excludes the undefined ratio 0/0, and AI levels are ≥ 0 as in Section 2
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Proposition 4.2, p. 13

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

/-- Proposition 4.2 (arXiv:2605.11350v2, p. 13). For every `ε > 0` there are a concave production
function `p` (the Section 2 class), a linear cost `γe`, a skill `s ≥ 0` and `q ∈ (0, 1)` such
that, with `h(s, a) = s + a`, `inf_{a_ℓ < a_h} p⋆(s, a_h, q)/p⋆(s, a_ℓ, q) ≤ ε`; stated with a
witnessing pair `0 ≤ a_ℓ < a_h`, `p⋆(s, a_ℓ, q) > 0`, `p⋆(s, a_h, q) ≤ ε p⋆(s, a_ℓ, q)`. -/
theorem proposition_4_2 (ε : ℝ) (hε : 0 < ε) :
    ∃ (p : ℝ → ℝ) (γ s q : ℝ), 0 < γ ∧ IsProductionFn p γ ∧ 0 ≤ s ∧ 0 < q ∧ q < 1 ∧
      ∃ al ah : ℝ, 0 ≤ al ∧ al < ah ∧
        0 < pstar p (fun s a => s + a) γ s al q ∧
        pstar p (fun s a => s + a) γ s ah q ≤ ε * pstar p (fun s a => s + a) γ s al q := by sorry

end HumanAIProd
