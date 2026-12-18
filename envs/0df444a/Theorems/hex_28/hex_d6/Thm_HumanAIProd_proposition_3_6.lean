-- Prove2me | Theorems.hex_28.hex_d6.Thm_HumanAIProd_proposition_3_6
-- name    : HumanAIProd.proposition_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:53.021303+00:00
-- url     : https://prove2.me/theorems/28d6d5fc-9d0b-53b6-9cbb-e7b037325740
-- title:
--   Proposition 3.6 — two states: N-shaped P iff Δ₁ > 0 and μ > μ̄₂ (corrected: increasing phase on I₁ needs an unclipped I₁; part 2 needs w₂'(g(s₁)) > 0)
-- statement:
--   Setting of Theorem 1 with two states $0\le s_1<s_2$ and $\mu>0$. Write $g_1=g(s_1)$ ($g_1\ge0$, $h(s_1,g_1)=x^\star$), $\Delta_1$ for the semi-elasticity gap of Definition 3.1 at $g_1$, and
--   $$\bar\mu_2=\frac{\lambda(0)^2p'(h(s_2,g_1))\frac{h_a(s_2,g_1)}{h_a(s_1,g_1)}}{\lambda'(0)\big(p(h(s_2,g_1))-p(x^\star)\big)-\lambda(0)p'(h(s_2,g_1))\frac{h_a(s_2,g_1)}{h_a(s_1,g_1)}}.$$
--   1. If $\Delta_1>0$ and $\mu>\bar\mu_2$, then $P$ has a decreasing region in $I_1$ when $I_1\ne\emptyset$ (some $a_1<a_2$ in $I_1$ with $P$ strictly decreasing on $[a_1,a_2]$), is increasing-then-decreasing on $I_1$ when moreover $h(s_2,0)\le x^\star$, and is (weakly) increasing on $I_0$ and on $I_2$.
--   2. If $\Delta_1\le0$ or $\mu\le\bar\mu_2$, and $w_2'(g_1)>0$, then $P$ is (weakly) increasing on $[0,\infty)$.
--
--   In both parts $g_1$ exists and $p(h(s_2,g_1))>p(x^\star)$, so that $\Delta_1$ is defined. The condition $h(s_2,0)\le x^\star$ for the increasing phase in part 1 and $w_2'(g_1)>0$ in part 2 are not in the paper; see the differences below.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - encoding: π is the steady state of the birth–death chain, given by Equation (2) through Lemma A.1 ([GS01]) → π defined by the closed form (2); reason: Lemma A.1 is quoted from [GS01] and excluded from the mission; (2) is the paper's own formula
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
--   - encoding: I_m = [(g(s_{m+1}))⁺, (g(s_m))⁺), I₀ = [(g(s₁))⁺, ∞), I_N = [0, (g(s_N))⁺) with h(s, g(s)) = x⋆ → I_m = {a ≥ 0 : h(s_m, a) < x⋆ ≤ h(s_{m+1}, a)}, I₀ = {a ≥ 0 : x⋆ ≤ h(s₁, a)}, I_N = {a ≥ 0 : h(s_N, a) < x⋆}; reason: the same sets for h continuous and increasing in a; this also fixes g(s) = +∞ when h(s, ·) never reaches x⋆
--   - reading: Theorem 1 / Proposition 3.6 / Lemmas 3.5, B.4: h(s, a) = b(s) + w₁(s)w₂(a) with b, w₁, w₂ ≥ 0 increasing and differentiable → the same, together with the Section 2 standing assumption that h is ≥ 0, increasing and differentiable in s and in a (IsInteraction); reason: the Section 2 assumption on h (p. 5) governs the whole paper; footnote 5 uses it
--   - encoding: Δ_m > 0 (resp. < 0) for Δ_m of Definition 3.1 at a = g(s_m); footnote 5 asserts the logarithm/denominator arguments are positive → some g₀ ≥ 0 with h(s_m, g₀) = x⋆ exists, p(h(s_{m+1}, g₀)) − p(x⋆) > 0, and Δ_m > 0 (resp. < 0) at g₀; reason: Δ_m is undefined when g(s_m) does not exist or the denominator vanishes; this only excludes cases where the source's quantity is undefined
--   - reading: 'increasing-then-decreasing on I₁' → IncThenDec: a turning point τ ∈ I₁ with a nondegenerate strictly increasing phase and a strictly decreasing phase; reason: the full-strength reading (BRIEF); the proof's P'_+(g(s₂)) > 0 is meant to give the increasing phase
--   - correction: part 1: when Δ₁ > 0 and μ > μ̄₂, P is increasing-then-decreasing on I₁ and (weakly) increasing on I₀ and I₂ → part 1: when Δ₁ > 0 and μ > μ̄₂, P has a (strictly) decreasing region in I₁ (if I₁ ≠ ∅) and is (weakly) increasing on I₀ and I₂; it is increasing-then-decreasing on I₁ when moreover h(s₂, 0) ≤ x⋆, i.e. the left endpoint of I₁ is g(s₂) ≥ 0 rather than clipped at 0; reason: the proof evaluates P'_+ at g(s₂) (p. 34), which lies outside [0, ∞) when h(s₂, 0) > x⋆; then P can be strictly decreasing on all of I₁. Counterexample: s = (0, 5), b(s) = s, w₁(s) = 1 + s, w₂(a) = a, p = 1 − e^{−x}, γ = e^{−1} (x⋆ = 1), λ(e) = 1 + e: Δ₁ ≈ 0.9997 > 0, μ̄₂ ≈ 2.7·10⁻⁴, and for every μ > 0.58 P is strictly decreasing on I₁ = [0, 1). The sign of P'_-(g(s₁)) (p. 34) still gives the decreasing region, and the I₀, I₂ claims do not use the left endpoint, so only the increasing phase carries the added condition
--   - correction: part 2 holds whenever Δ₁ ≤ 0 or μ ≤ μ̄₂ → part 2 also assumes w₂'(g₁) > 0; reason: when w₂'(g₁) = 0 both terms of Δ₁ vanish (Δ₁ = 0), but P can decrease near g₁. Counterexample: s = (0, 1), b(s) = s, w₁(s) = 1 + s, w₂(a) = (a − 1)³ + 1, p = 1 − e^{−x}, γ = e^{−1}, λ(e) = 1 + e, μ = 1: Δ₁ = 0, yet P is strictly decreasing just left of g₁ = 1. The paper asserts w₂' > 0 (p. 31)
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Proposition 3.6, p. 11

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

/-- Proposition 3.6 (arXiv:2605.11350v2, p. 11), corrected. Two states `s₁ < s₂`,
`h(s, a) = b(s) + w₁(s) w₂(a)` with `b, w₁, w₂ ≥ 0` (weakly) increasing and differentiable.
Write `g₁ = g(s₁)`.
1. If `Δ₁ > 0` and `μ > μ̄₂`: `P` has a (strictly) decreasing region in `I₁` (when `I₁ ≠ ∅`) and is (weakly)
   increasing on `I₀` and `I₂`; if moreover `h(s₂, 0) ≤ x⋆` (`I₁` not clipped at `0`; added by the
   correction), `P` is increasing-then-decreasing on `I₁`.
2. If `Δ₁ ≤ 0` or `μ ≤ μ̄₂`, and `w₂'(g₁) > 0` (added by the correction), `P` is (weakly)
   increasing on `[0, ∞)`. -/
theorem proposition_3_6 (p b w1 w2 lam : ℝ → ℝ) (γ μ s1 s2 : ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hh : IsInteraction (fun s a => b s + w1 s * w2 a))
    (hb : IsFactor b) (hw1 : IsFactor w1) (hw2 : IsFactor w2)
    (hlam : IsTransition lam) (hμ : 0 < μ) (hs1 : 0 ≤ s1) (hs12 : s1 < s2) :
    ((∃ g1 : ℝ, IsGEnd (fun s a => b s + w1 s * w2 a) (xstar p γ) s1 g1 ∧
          0 < p (b s2 + w1 s2 * w2 g1) - p (xstar p γ) ∧
          0 < deltaGap p (fun s a => b s + w1 s * w2 a) lam (xstar p γ) (twoSkills s1 s2) 1 s2 g1 ∧
          mubar2 p (fun s a => b s + w1 s * w2 a) lam (xstar p γ) s1 s2 g1 < μ) →
        ((Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) 2 (twoSkills s1 s2) 1).Nonempty →
          ∃ a1 ∈ Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) 2 (twoSkills s1 s2) 1,
          ∃ a2 ∈ Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) 2 (twoSkills s1 s2) 1, a1 < a2 ∧
            StrictAntiOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ 2 (twoSkills s1 s2))
              (Set.Icc a1 a2)) ∧
          (b s2 + w1 s2 * w2 0 ≤ xstar p γ →
            IncThenDec (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ 2 (twoSkills s1 s2))
              (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) 2 (twoSkills s1 s2) 1)) ∧
          MonotoneOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ 2 (twoSkills s1 s2))
            (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) 2 (twoSkills s1 s2) 0) ∧
          MonotoneOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ 2 (twoSkills s1 s2))
            (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) 2 (twoSkills s1 s2) 2)) ∧
      ((∃ g1 : ℝ, IsGEnd (fun s a => b s + w1 s * w2 a) (xstar p γ) s1 g1 ∧
          0 < deriv w2 g1 ∧
          0 < p (b s2 + w1 s2 * w2 g1) - p (xstar p γ) ∧
          (deltaGap p (fun s a => b s + w1 s * w2 a) lam (xstar p γ) (twoSkills s1 s2) 1 s2 g1 ≤ 0 ∨
            μ ≤ mubar2 p (fun s a => b s + w1 s * w2 a) lam (xstar p γ) s1 s2 g1)) →
        MonotoneOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ 2 (twoSkills s1 s2))
          (Set.Ici 0)) := by sorry

end HumanAIProd
