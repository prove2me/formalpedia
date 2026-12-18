-- Prove2me | Theorems.hex_37.hex_24.Thm_HumanAIProd_theorem_C_3
-- name    : HumanAIProd.theorem_C_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:55.171511+00:00
-- url     : https://prove2.me/theorems/37240b6c-07df-5f32-aa44-fba10d885c1b
-- title:
--   Theorem C.3 — relaxed IARA: p⋆ weakly decreasing then possibly increasing; relaxed DARA: weakly increasing
-- statement:
--   Let $p$ be a concave production function (Section 2 class), $h$ increasing in both arguments, $c(e)=\gamma e$, $s\ge0$ with $h(s,0)<x^\star$ and $0<q<1$.
--   1. If $p$ satisfies relaxed IARA, $\bar a\mapsto p^\star(s,\bar a,q)$ is (weakly) decreasing then possibly increasing: either for some $\tau\in(0,\infty)$ it is weakly decreasing on $[0,\tau]$ and weakly increasing on $[\tau,\infty)$, or ($\tau=\infty$) it is weakly decreasing on $[0,\infty)$.
--   2. If $p$ satisfies relaxed DARA, $\bar a\mapsto p^\star(s,\bar a,q)$ is (weakly) increasing on $[0,\infty)$.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
--   - reading: '(weakly) decreasing then possibly increasing in ā' → ∃ τ ∈ (0, ∞) with AntitoneOn on [0, τ] and MonotoneOn on [τ, ∞), or AntitoneOn on [0, ∞) (τ = ∞); reason: the proof's threshold τ = sup{z ≥ 0 : M(s, z, q) ≥ γ} ∈ (0, ∞]
--   - encoding: relaxed IARA: points with p' = p'' = 0 have A = +∞ → araExt in EReal, ⊤ where p'(x) = 0, ordered with MonotoneOn; reason: for concave nondecreasing p, p'(x) = 0 forces p''(x) = 0; no EReal arithmetic is used
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Theorem C.3, p. 38

import Definitions.hex_b2.hex_33.Def_HumanAIProd_Unreliable

namespace HumanAIProd

open Set

/-- Theorem C.3 (arXiv:2605.11350v2, p. 38). Let `p` be a concave production function, `h`
increasing in both arguments, `c(e) = γe`, `h(s, 0) < x⋆` and `0 < q < 1`.
1. If `p` satisfies relaxed IARA, `ā ↦ p⋆(s, ā, q)` is (weakly) decreasing then possibly
   increasing: for some `τ ∈ (0, ∞)` it is (weakly) decreasing on `[0, τ]` and (weakly)
   increasing on `[τ, ∞)`, or (`τ = ∞`) it is (weakly) decreasing on `[0, ∞)`.
2. If `p` satisfies relaxed DARA, `ā ↦ p⋆(s, ā, q)` is (weakly) increasing on `[0, ∞)`. -/
theorem theorem_C_3 (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ s q : ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hh : IsInteraction h) (hs : 0 ≤ s) (hhs : h s 0 < xstar p γ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (IsRelaxedIARA p →
        (∃ τ : ℝ, 0 < τ ∧ AntitoneOn (fun abar => pstar p h γ s abar q) (Icc 0 τ) ∧
            MonotoneOn (fun abar => pstar p h γ s abar q) (Ici τ)) ∨
          AntitoneOn (fun abar => pstar p h γ s abar q) (Ici 0)) ∧
      (IsRelaxedDARA p → MonotoneOn (fun abar => pstar p h γ s abar q) (Ici 0)) := by sorry

end HumanAIProd
