-- Prove2me | solution 1 for PriorAgnosticAgg.fAlphaGamma_reduces
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:38:11.769659+00:00
-- url     : https://prove2.me/submissions/e1ed804e-d923-4e0d-af63-0eb428d54b13

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg

/-- Definition 5.2 generalizes Definition 3.1 (arXiv:2604.24517v2, pp. 8 and 23): for a prior mean
`μ ∈ (0,1)`, `f_{α,0} = f_α`, and for `μ = 1/2` (zero prior log-odds) `f_{α,γ} = f_α` for every `γ`. -/
theorem fAlphaGamma_reduces (α γ μ : ℝ) (hμ : μ ∈ Set.Ioo (0:ℝ) 1) :
    fAlphaGamma α 0 μ = fAlpha α ∧ fAlphaGamma α γ (1 / 2) = fAlpha α := by
  obtain ⟨h0, h1⟩ := hμ
  constructor
  · funext x₁ x₂
    unfold fAlphaGamma fAlpha
    rw [if_neg (not_le.2 h0), if_neg (not_le.2 h1), Real.rpow_zero, one_mul]
  · funext x₁ x₂
    unfold fAlphaGamma fAlpha
    have e : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
    rw [if_neg (by norm_num), if_neg (by norm_num), e, Real.one_rpow, one_mul]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (α γ μ : ℝ) (hμ : μ ∈ Set.Ioo (0:ℝ) 1) :
    fAlphaGamma α 0 μ = fAlpha α ∧ fAlphaGamma α γ (1 / 2) = fAlpha α :=
  fAlphaGamma_reduces α γ μ hμ
