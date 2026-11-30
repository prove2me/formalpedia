-- Prove2me | Theorems.hex_47.hex_90.Thm_Auto_bump_triangle
-- name    : Auto.bump_triangle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:21:58.421743+00:00
-- url     : https://prove2.me/theorems/4790a0d1-ea31-45c0-9bea-e9af9fa43042
-- title:
--   Auto: bump triangle
-- statement:
--   **Proposition (bump triangle).**
--
--   Let $\alpha_0,\alpha_1\in\mathbb{R}^2$ and let $\alpha_2=c_0\alpha_0+c_1\alpha_1$ be a non-trivial
--   linear combination of $\alpha_0,\alpha_1$, i.e. $c_0\not=0, c_1\not=0$.
--   Let
--
--   $$
--   \tilde{C}_{\text{bump triangle},c_0,c_1}=\max(2|c_0|, (2|c_0|)^{-1},2|c_1|, (2|c_1|)^{-1}),
--   $$
--
--   $$
--   C_{\text{bump triangle},c_0,c_1,n_0,n_1}=\max(\tilde{C}_{\text{bump triangle},c_0,c_1}^{n_0},
--       \tilde{C}_{\text{bump triangle},c_0,c_1}^{n_1}).
--   $$
--
--   Then
--
--   $$
--   \langle x\cdot \alpha_0\rangle_{(s_0)}^{n_0} \langle x\cdot \alpha_1\rangle_{(s_1)}^{n_1}
--   \le C_{\text{bump triangle},c_0,c_1,n_0,n_1}(\langle x\cdot \alpha_0\rangle_{(s_0)}^{n_0}\langle
--   x\cdot \alpha_2\rangle_{(s_1)}^{n_1} + \langle x\cdot \alpha_2\rangle_{(s_0)}^{n_0}\langle x\cdot
--   \alpha_1\rangle_{(s_1)}^{n_1}).
--   $$
--
--   See also `Auto.bump_triangle`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7779-L7794
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7779-L7794

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.bump_triangle
    (α₀ α₁ α₂ x : EuclideanSpace ℝ (Fin 2))
    (c₀ c₁ n₀ n₁ s₀ s₁ : ℝ)
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (hα₂ : α₂ = c₀ • α₀ + c₁ • α₁) :
    scaledBracketBumpReal n₀ s₀ (inner ℝ x α₀) *
        scaledBracketBumpReal n₁ s₁ (inner ℝ x α₁) ≤
      C_bumpTriangle c₀ c₁ n₀ n₁ *
        (scaledBracketBumpReal n₀ s₀ (inner ℝ x α₀) *
            scaledBracketBumpReal n₁ s₁ (inner ℝ x α₂) +
          scaledBracketBumpReal n₀ s₀ (inner ℝ x α₂) *
            scaledBracketBumpReal n₁ s₁ (inner ℝ x α₁)) := by sorry
