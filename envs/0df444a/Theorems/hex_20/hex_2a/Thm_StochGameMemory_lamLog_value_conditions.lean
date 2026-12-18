-- Prove2me | Theorems.hex_20.hex_2a.Thm_StochGameMemory_lamLog_value_conditions
-- name    : StochGameMemory.lamLog_value_conditions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:24:17.763795+00:00
-- url     : https://prove2.me/theorems/202af2bc-2a4d-5b46-bc4c-064459f7fbae
-- title:
--   Value conditions (13) and (21) for $\lambda(s)=1/(s\ln^2 s)$ from a power rate
-- statement:
--   Let $w_\lambda:Z\to\mathbb R$ ($\lambda>0$) and $V:Z\to\mathbb R$ satisfy $|w_\lambda(z)-V(z)|\le C\lambda^\beta$ for $0<\lambda<\lambda_1$, with $\beta,C,\lambda_1>0$. Let $0<\varepsilon<1/4$, $\gamma=1+\varepsilon/9$, $\lambda(s)=\dfrac1{s\ln^2 s}$ and $s_k=\gamma^kM$. Then there is $M_1>0$ such that for every $M\ge M_1$:
--
--   1. for every level $k\ge0$ and state $z$,
--   $$|w_{\lambda(s_k)}(z)-w_{\lambda(s_{k+1})}(z)|\le\frac{\varepsilon(\gamma-1)}{32\ln^2 s_{k+1}};$$
--   2. for every state $z$, $V(z)-\varepsilon/8\le w_{\lambda(M)}(z)-1/\ln M$.
--
--   Applied to the discounted values these are exactly the properties of $s\mapsto v_{\lambda(s)}$ used for inequalities (21) and (13) of the paper.
-- source:
--   Hansen, Ibsen-Jensen, Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Section 4, pp. 13-15 (PDF 14-16), inequalities (13) and (21)

import Mathlib
import Definitions.hex_a9.hex_8b.Def_StochGameMemory_SigmaEML

namespace StochGameMemory

/-- If `w_λ` converges to `V` at a power rate, `|w_λ(z) − V(z)| ≤ C λ^β` for `0 < λ < λ₁`, then
for `λ(s) = 1/(s ln² s)`, `γ = 1 + ε/9` and every large `M`: adjacent memory levels
`s = γ^k M` and `γ s` have `|w_{λ(s)} − w_{λ(γ s)}| ≤ ε(γ − 1)/(32 ln²(γ s))` (the input of
(21)), and `w_{λ(M)} − 1/ln M ≥ V − ε/8` (inequality (13) at `s = M`). -/
theorem lamLog_value_conditions {Z : Type*} (w : ℝ → Z → ℝ) (V : Z → ℝ) (β C lam₁ : ℝ)
    (hβ : 0 < β) (hC : 0 < C) (hlam₁ : 0 < lam₁)
    (hw : ∀ lam : ℝ, 0 < lam → lam < lam₁ → ∀ z, |w lam z - V z| ≤ C * lam ^ β)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ M : ℝ, M₁ ≤ M →
      (∀ (k : ℕ) (z : Z), |w (lamLog (sOf ε M k)) z - w (lamLog (sOf ε M (k + 1))) z| ≤
          ε * (gammaEps ε - 1) / (32 * Real.log (sOf ε M (k + 1)) ^ 2)) ∧
      (∀ z, V z - ε / 8 ≤ w (lamLog M) z - 1 / Real.log M) := by sorry

end StochGameMemory
