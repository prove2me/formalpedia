-- Prove2me | Theorems.hex_1d.hex_25.Thm_HumanAIProd_lemma_3_4
-- name    : HumanAIProd.lemma_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:52.372233+00:00
-- url     : https://prove2.me/theorems/1d259557-b178-5870-8fba-9ef7fca6583c
-- title:
--   Lemma 3.4 — derivative of the steady-state productivity P on I_m
-- statement:
--   Setting of Proposition 3.3. Let $m\in[N-1]$, $A_{k,m}(a)=1/\prod_{i=k}^m\lambda(x^\star-h(s_i,a))$ ($k\in[m]$), $B_{k,m}=\lambda(0)^{k-m-1}$ ($k\in[N]\setminus[m]$) and $D(a)=\sum_{k=1}^m\frac{A_{k,m}(a)}{\mu^{k-1}}+\sum_{k=m+1}^N\frac{B_{k,m}}{\mu^{k-1}}$. For every $a\in I_m$ the steady-state productivity $P(a)=\sum_k\pi_k(a)p^\star(s_k,a)$ has derivative, relative to $I_m$ (a right derivative at the left endpoint of $I_m$),
--   $$P'(a)=\frac1{D(a)^2}\Big[\Big(\sum_{k=m+1}^N\frac{B_{k,m}}{\mu^{k-1}}\frac{d}{da}p(h(s_k,a))\Big)D(a)-\Big(\sum_{k=m+1}^N\frac{B_{k,m}}{\mu^{k-1}}\big(p(h(s_k,a))-p(x^\star)\big)\Big)\sum_{k=1}^m\frac{A'_{k,m}(a)}{\mu^{k-1}}\Big].$$
--   Here $I_m=\{a\ge0:h(s_m,a)<x^\star\le h(s_{m+1},a)\}$, i.e. $[(g(s_{m+1}))^+,(g(s_m))^+)$.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - encoding: π is the steady state of the birth–death chain, given by Equation (2) through Lemma A.1 ([GS01]) → π defined by the closed form (2); reason: Lemma A.1 is quoted from [GS01] and excluded from the mission; (2) is the paper's own formula
--   - encoding: S = (s₁ < s₂ < ⋯ < s_N) ∈ 𝒮, skills s ≥ 0 → N ≥ 1 and s : ℕ → ℝ used at indices 1, …, N with 0 ≤ s₁ < ⋯ < s_N; reason: the same skill sets
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
--   - encoding: I_m = [(g(s_{m+1}))⁺, (g(s_m))⁺), I₀ = [(g(s₁))⁺, ∞), I_N = [0, (g(s_N))⁺) with h(s, g(s)) = x⋆ → I_m = {a ≥ 0 : h(s_m, a) < x⋆ ≤ h(s_{m+1}, a)}, I₀ = {a ≥ 0 : x⋆ ≤ h(s₁, a)}, I_N = {a ≥ 0 : h(s_N, a) < x⋆}; reason: the same sets for h continuous and increasing in a; this also fixes g(s) = +∞ when h(s, ·) never reaches x⋆
--   - encoding: P'(a) for a ∈ I_m (the left endpoint of I_m belongs to I_m) → HasDerivWithinAt P (formula) I_m a; reason: at interior points this is the ordinary derivative; at the left endpoint it is the one-sided derivative, which is what the formula gives there
--   - reading: Lemma 3.4 is stated inside Section 3, whose main theorem assumes h = b(s) + w₁(s)w₂(a) → h is any skill–AI interaction function of Section 2; reason: the lemma's statement does not restrict h, and its proof (Appendix B.4) uses only Proposition 2.3 and (2)
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Lemma 3.4, p. 10

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

/-- Lemma 3.4 (arXiv:2605.11350v2, p. 10). For `m ∈ [N − 1]` and every `a ∈ I_m`, the steady-state
productivity `P` has derivative (one-sided, within `I_m`, at the left endpoint)
`P'(a) = D(a)⁻² [(∑_{k=m+1}^N B_{k,m}/μ^{k−1} d/da p(h(s_k, a))) D(a)
  − (∑_{k=m+1}^N B_{k,m}/μ^{k−1} (p(h(s_k, a)) − p(x⋆))) (∑_{k=1}^m A'_{k,m}(a)/μ^{k−1})]`,
`D(a) = ∑_{k=1}^m A_{k,m}(a)/μ^{k−1} + ∑_{k=m+1}^N B_{k,m}/μ^{k−1}`. -/
theorem lemma_3_4 (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ : ℝ) (lam : ℝ → ℝ) (μ : ℝ) (N : ℕ)
    (s : ℕ → ℝ) (hγ : 0 < γ) (hp : IsProductionFn p γ) (hh : IsInteraction h)
    (hlam : IsTransition lam) (hμ : 0 < μ) (hS : IsSkillSet N s)
    (m : ℕ) (hm1 : 1 ≤ m) (hmN : m < N) (a : ℝ) (ha : a ∈ Imid h (xstar p γ) N s m) :
    HasDerivWithinAt (prodSS p h γ lam μ N s) (derivFormula p h lam (xstar p γ) μ N s m a)
      (Imid h (xstar p γ) N s m) a := by sorry

end HumanAIProd
