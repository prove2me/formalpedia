-- Prove2me | Theorems.hex_30.hex_09.Thm_HumanAIProd_theorem_3
-- name    : HumanAIProd.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:56.697159+00:00
-- url     : https://prove2.me/theorems/30095914-9c55-569d-8dca-3553526e8d0b
-- title:
--   Theorem 3 — AI literacy: multimodal skill distribution beyond a threshold ã iff Condition 5.3
-- statement:
--   Let $p(x)=\min(1,\beta x)$, $c(e)=\gamma e$ with $\beta>\gamma>0$, $h(s,a)=s+a$, $\lambda>0$ an increasing transition function, $v(s)\in[1/2,1]$ increasing, concave and differentiable on $[0,\infty)$ with $v(0)=1/2$, and $0<q<1$. Let $\pi(\mu,\bar a,q,S)$ be the steady state (2) with up-rates $\lambda(e^\star_v(s_k,\bar a,q))$ and down-rate $\mu$.
--   1. If Condition 5.3 holds, there is $\tilde a\ge0$ such that: for every $\bar a>\tilde a$ there are $\mu>0$ and $S\in\mathcal S$ with $\pi(\mu,\bar a,q,S)$ multimodal, and for every $0\le\bar a\le\tilde a$, $\pi(\mu,\bar a,q,S)$ is unimodal for all $\mu>0$ and $S\in\mathcal S$. In case (a) of Condition 5.3 ($\omega<0$) the threshold is $\tilde a=0$ (footnote 12).
--   2. If Condition 5.3 does not hold, $\pi(\mu,\bar a,q,S)$ is unimodal for all $\bar a\ge0$, $\mu>0$ and $S\in\mathcal S$.
--
--   Skill sets are $S=(s_1<\dots<s_N)$, $N\ge1$, $s_1\ge0$; Condition 5.3 requires the critical skill $\tilde s$ to be finite, with its case-(b) inequality multiplied out.
--
--   Differences from the source:
--   - encoding: p(x) = min(1, βx) on x ≥ 0 → fun x => min 1 (β * x) on ℝ; reason: only evaluated at x ≥ 0
--   - encoding: Condition 5.3 with s̃ = v⁻¹(·), v⁻¹ = ∞ when not achieved, and the quotient ((1 − 2q)v(s̃) + q)/((1 − 2q)v'(s̃)) → Condition53: s̃ finite (least crossing point) and, in case (b), the quotient multiplied out; reason: never lets 1/0 = 0 make the bound true; s̃ = ∞ makes the condition false as intended
--   - encoding: π is the steady state of the birth–death chain, given by Equation (2) through Lemma A.1 ([GS01]) → π defined by the closed form (2); reason: Lemma A.1 is quoted from [GS01] and excluded from the mission; (2) is the paper's own formula
--   - encoding: S = (s₁ < s₂ < ⋯ < s_N) ∈ 𝒮, skills s ≥ 0 → N ≥ 1 and s : ℕ → ℝ used at indices 1, …, N with 0 ≤ s₁ < ⋯ < s_N; reason: the same skill sets
--   - reading: λ(·) > 0 increasing (Section 5) → λ e > 0 for e ≥ 0 and StrictMonoOn λ [0, ∞); reason: Section 5 standing assumption, p. 17
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Theorem 3, p. 19

import Definitions.hex_f4.hex_d7.Def_HumanAIProd_Literacy

namespace HumanAIProd

open Set

/-- Theorem 3 (arXiv:2605.11350v2, p. 19). Let `p(x) = min(1, βx)`, `c(e) = γe` with `β > γ > 0`,
`λ > 0` an increasing transition function, `v(s) ∈ [1/2, 1]` increasing, concave and
differentiable with `v(0) = 1/2`, and `0 < q < 1`.
1. If Condition 5.3 holds, there is `ã ≥ 0` such that for every `ā > ã` some `μ > 0` and some
   `S ∈ 𝒮` make `π(μ, ā, q, S)` multimodal, while for every `0 ≤ ā ≤ ã`, `π(μ, ā, q, S)` is
   unimodal for all `μ > 0` and `S ∈ 𝒮`. In case (a) of Condition 5.3 (`ω < 0`), `ã = 0`
   (footnote 12).
2. Otherwise `π(μ, ā, q, S)` is unimodal for all `ā ≥ 0`, `μ > 0` and `S ∈ 𝒮`. -/
theorem theorem_3 (β γ q : ℝ) (v lam : ℝ → ℝ) (hγ : 0 < γ) (hβ : γ < β)
    (hlam : ∀ e, 0 ≤ e → 0 < lam e) (hlam' : StrictMonoOn lam (Ici 0)) (hv : IsAccuracy v)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (Condition53 v β γ q →
        ∃ atil : ℝ, 0 ≤ atil ∧ (omega β γ q < 0 → atil = 0) ∧
          (∀ abar, atil < abar → ∃ μ : ℝ, 0 < μ ∧ ∃ (N : ℕ) (s : ℕ → ℝ), IsSkillSet N s ∧
            IsMultimodal N (piV (fun x => min 1 (β * x)) γ v lam μ abar q N s)) ∧
          (∀ abar, 0 ≤ abar → abar ≤ atil → ∀ μ : ℝ, 0 < μ → ∀ (N : ℕ) (s : ℕ → ℝ),
            IsSkillSet N s → IsUnimodal N (piV (fun x => min 1 (β * x)) γ v lam μ abar q N s))) ∧
      (¬ Condition53 v β γ q → ∀ abar, 0 ≤ abar → ∀ μ : ℝ, 0 < μ → ∀ (N : ℕ) (s : ℕ → ℝ),
        IsSkillSet N s → IsUnimodal N (piV (fun x => min 1 (β * x)) γ v lam μ abar q N s)) := by sorry

end HumanAIProd
