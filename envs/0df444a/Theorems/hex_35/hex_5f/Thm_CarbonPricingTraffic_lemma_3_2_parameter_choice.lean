-- Prove2me | Theorems.hex_35.hex_5f.Thm_CarbonPricingTraffic_lemma_3_2_parameter_choice
-- name    : CarbonPricingTraffic.lemma_3_2_parameter_choice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:30:49.868428+00:00
-- url     : https://prove2.me/theorems/355fb30a-5e02-5546-bcfb-d01d5da35359
-- title:
--   Lemma 3.2 (footnote 3): the choice of $a_1,a_2$ yields the smoothness parameters
-- statement:
--   Let $A\ge1$ and $\gamma\ge1$, and let $c_{xy}=c(x)^\top y$, $c_{yy}=c(y)^\top y$ and $c_{xx}=c(x)^\top x$ be real numbers. Suppose Perakis' inequality
--   $$
--   c(x)^\top y\le\bigl(1+A(a_2-1)\bigr)\,c(y)^\top y+A\,a_1\,c(x)^\top x
--   $$
--   holds for every $a_1\in[0,1/A]$ and $a_2\ge1$ with $a_1a_2\ge\gamma^2/4$. Then $c(x)^\top y\le\alpha\,c(y)^\top y+\beta\,c(x)^\top x$ with
--   $$
--   (\alpha,\beta)=\begin{cases}\bigl(1,\tfrac{\gamma^2A}{4}\bigr),&\gamma^2\le\tfrac{2}{A},\\[2pt]\bigl(\tfrac{\gamma^2A^2}{2}-A+1,\tfrac12\bigr),&\text{otherwise.}\end{cases}
--   $$
--
--   This is the step "suitable choices of $a_1$ and $a_2$, under a case distinction on $\gamma^2\le 2/A$, yield the presented bounds" in footnote 3. It produces the smoothness parameters of Lemma 3.2: take $a_1=\gamma^2/4$, $a_2=1$ in the first case, and $a_1=1/(2A)$, $a_2=\gamma^2A/2$ in the second.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 16, footnote 3 (to Lemma 3.2)

import Mathlib

namespace CarbonPricingTraffic

/-- **The parameter choice in footnote 3 behind Lemma 3.2** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 16, footnote 3). Suppose the
inequality `c(x)ᵀy ≤ (1 + A (a₂ − 1)) c(y)ᵀy + A a₁ c(x)ᵀx` from Perakis' argument holds for all
`a₁ ∈ [0, 1/A]` and `a₂ ≥ 1` with `a₁ a₂ ≥ γ²/4`, where `A, γ ≥ 1`. Choosing `a₁ = γ²/4`, `a₂ = 1`
if `γ² ≤ 2/A`, and `a₁ = 1/(2A)`, `a₂ = γ²A/2` otherwise, gives
`c(x)ᵀy ≤ α c(y)ᵀy + β c(x)ᵀx` with `(α, β) = (1, γ²A/4)` resp. `(γ²A²/2 − A + 1, 1/2)`. -/
theorem lemma_3_2_parameter_choice (A γ cxy cyy cxx : ℝ) (hA : 1 ≤ A) (hγ : 1 ≤ γ)
    (hper : ∀ a₁ a₂ : ℝ, 0 ≤ a₁ → a₁ ≤ 1 / A → 1 ≤ a₂ → γ ^ 2 / 4 ≤ a₁ * a₂ →
      cxy ≤ (1 + A * (a₂ - 1)) * cyy + A * a₁ * cxx) :
    cxy ≤ (if γ ^ 2 ≤ 2 / A then 1 else γ ^ 2 * A ^ 2 / 2 - A + 1) * cyy +
      (if γ ^ 2 ≤ 2 / A then γ ^ 2 * A / 4 else 1 / 2) * cxx := by sorry

end CarbonPricingTraffic
