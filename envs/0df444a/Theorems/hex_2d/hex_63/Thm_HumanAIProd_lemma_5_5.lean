-- Prove2me | Theorems.hex_2d.hex_63.Thm_HumanAIProd_lemma_5_5
-- name    : HumanAIProd.lemma_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:02.798498+00:00
-- url     : https://prove2.me/theorems/2d63f147-6941-59ed-bb58-c1bb53d4ea2b
-- title:
--   Lemma 5.5 — effort decreasing in skill ⇒ unimodal steady state for every μ and S
-- statement:
--   Let $\lambda>0$ be increasing, and fix $\bar a\ge0$ and $q\in[0,1]$. If $s\mapsto e^\star_v(s,\bar a,q)$ is (weakly) decreasing on $[0,\infty)$, then for every $\mu>0$ and every skill set $S\in\mathcal S$ the steady state $\pi(\mu,\bar a,q,S)$ (Equation (2) with up-rates $\lambda(e^\star_v(s_k,\bar a,q))$) is unimodal. Stated for every production function $p$, cost slope $\gamma$ and accuracy $v$ with values in $[1/2,1]$.
--
--   Differences from the source:
--   - generalization: Section 5 setting p(x) = min(1, βx), β > γ, v increasing concave with v(0) = 1/2 → any production function p, any γ, any v with values in [1/2, 1] on [0, ∞), any ā ≥ 0; reason: the conclusion depends only on the rates λ(e⋆_v(s_k, ā, q)); Proposition D.3 applies the lemma to a general concave p and a constant v, and the Section 5 setting is a special case
--   - reading: 'e⋆_v decreasing in s' → AntitoneOn (s ↦ e⋆_v(s, ā, q)) [0, ∞) (weak); reason: e⋆_v is 0 for all s ≥ 1/β, so only the weak reading can hold; the proofs (pp. 43, 45) use it weakly
--   - encoding: π is the steady state of the birth–death chain, given by Equation (2) through Lemma A.1 ([GS01]) → π defined by the closed form (2); reason: Lemma A.1 is quoted from [GS01] and excluded from the mission; (2) is the paper's own formula
--   - encoding: S = (s₁ < s₂ < ⋯ < s_N) ∈ 𝒮, skills s ≥ 0 → N ≥ 1 and s : ℕ → ℝ used at indices 1, …, N with 0 ≤ s₁ < ⋯ < s_N; reason: the same skill sets
--   - reading: λ(·) > 0 increasing (Section 5) → λ e > 0 for e ≥ 0 and StrictMonoOn λ [0, ∞); reason: Section 5 standing assumption, p. 17
--   - reading: the reliability q (Section 2: q ∈ [0, 1]; posteriors of Definition 5.1) → q ∈ [0, 1]; reason: the result fixes no range; at q ∈ {0, 1} with v = 1 a posterior is 0/0 exactly when its signal probability is 0, so the expected effort is well defined
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Lemma 5.5, p. 20

import Definitions.hex_f4.hex_d7.Def_HumanAIProd_Literacy

namespace HumanAIProd

open Set

/-- Lemma 5.5 (arXiv:2605.11350v2, p. 20). Let `λ > 0` be increasing, fix `ā ≥ 0` and
`q ∈ [0, 1]`. If `s ↦ e⋆_v(s, ā, q)` is (weakly) decreasing on `[0, ∞)`, then for every `μ > 0`
and every skill set `S ∈ 𝒮` the steady state `π(μ, ā, q, S)` is unimodal. Stated for every
production function `p`, cost slope `γ` and accuracy `v` with values in `[1/2, 1]`. -/
theorem lemma_5_5 (p : ℝ → ℝ) (γ : ℝ) (v lam : ℝ → ℝ) (abar q : ℝ)
    (hv : ∀ s, 0 ≤ s → 1 / 2 ≤ v s ∧ v s ≤ 1) (ha : 0 ≤ abar) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hlam : ∀ e, 0 ≤ e → 0 < lam e) (hlam' : StrictMonoOn lam (Ici 0))
    (hdec : AntitoneOn (fun s => effortV p γ v s abar q) (Ici 0)) :
    ∀ μ : ℝ, 0 < μ → ∀ (N : ℕ) (s : ℕ → ℝ), IsSkillSet N s →
      IsUnimodal N (piV p γ v lam μ abar q N s) := by sorry

end HumanAIProd
