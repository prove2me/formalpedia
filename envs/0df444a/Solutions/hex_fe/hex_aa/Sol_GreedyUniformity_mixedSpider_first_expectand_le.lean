-- Prove2me | solution 1 for GreedyUniformity.mixedSpider_first_expectand_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:42:40.647547+00:00
-- url     : https://prove2.me/submissions/27e02323-8758-4b91-b636-b8d79c729dcb

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Theorems.hex_2f.hex_a0.Thm_GreedyUniformity_half_two_pow_le_tuned_denom
public import Theorems.hex_f6.hex_a7.Thm_GreedyUniformity_inner_mem_mixedSpiderRelevant_iff
public import Theorems.hex_3f.hex_46.Thm_GreedyUniformity_leaf_mem_mixedSpiderRelevant
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_12.hex_4a.Thm_GreedyUniformity_mem_mixedSpiderArmPattern_iff
public import Theorems.hex_e4.hex_0b.Thm_GreedyUniformity_mixedSpiderArmFlip_center
public import Theorems.hex_34.hex_94.Thm_GreedyUniformity_mixedSpiderArmFlip_leaf
public import Theorems.hex_a8.hex_74.Thm_GreedyUniformity_mixedSpider_adj_center_inner
public import Theorems.hex_d5.hex_8e.Thm_GreedyUniformity_mixedSpider_adj_center_leaf
public import Theorems.hex_ef.hex_3f.Thm_GreedyUniformity_mixedSpider_adj_inner_center
public import Theorems.hex_7d.hex_8d.Thm_GreedyUniformity_mixedSpider_adj_inner_outer_iff
public import Theorems.hex_97.hex_c1.Thm_GreedyUniformity_mixedSpider_adj_leaf_center
public import Theorems.hex_62.hex_ba.Thm_GreedyUniformity_mixedSpider_adj_outer_inner_iff
public import Theorems.hex_dc.hex_5a.Thm_GreedyUniformity_mixedSpider_not_adj_center_outer
public import Theorems.hex_b2.hex_7b.Thm_GreedyUniformity_mixedSpider_not_adj_inner_leaf
public import Theorems.hex_a7.hex_84.Thm_GreedyUniformity_mixedSpider_not_adj_outer_leaf
public import Theorems.hex_4c.hex_50.Thm_GreedyUniformity_outer_mem_mixedSpiderRelevant_iff
attribute [local simp] GreedyUniformity.inner_mem_mixedSpiderRelevant_iff
attribute [local simp] GreedyUniformity.leaf_mem_mixedSpiderRelevant
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_mixedSpiderArmPattern_iff
attribute [local simp] GreedyUniformity.mixedSpiderArmFlip_center
attribute [local simp] GreedyUniformity.mixedSpiderArmFlip_leaf
attribute [local simp] GreedyUniformity.mixedSpider_adj_center_inner
attribute [local simp] GreedyUniformity.mixedSpider_adj_center_leaf
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_center
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_outer_iff
attribute [local simp] GreedyUniformity.mixedSpider_adj_leaf_center
attribute [local simp] GreedyUniformity.mixedSpider_adj_outer_inner_iff
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_center_outer
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_inner_leaf
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_outer_leaf
attribute [local simp] GreedyUniformity.outer_mem_mixedSpiderRelevant_iff



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) :
    mixedSpiderW k j ^ 2 /
        (mixedSpiderA k ^ 2 *
          (mixedSpiderA k + mixedSpiderW k j)) ≤
      2 * mixedSpiderW k j ^ 2 / (2 ^ k : ℚ) ^ 3 := by
  let N : ℚ := (2 ^ k : ℚ)
  let A : ℚ := mixedSpiderA k
  let W : ℚ := mixedSpiderW k j
  have hN : 0 < N := by
    dsimp [N]
    positivity
  have hA : N ≤ A := by
    dsimp [N, A, mixedSpiderA]
    linarith
  have hAW : N / 2 ≤ A + W := by
    dsimp [N, A, W]
    exact half_two_pow_le_tuned_denom hk hj
  have hA2 : N ^ 2 ≤ A ^ 2 := by
    nlinarith [sq_nonneg (A - N)]
  have hprod :
      N ^ 3 / 2 ≤ A ^ 2 * (A + W) := by
    calc
      N ^ 3 / 2 = N ^ 2 * (N / 2) := by ring
      _ ≤ A ^ 2 * (N / 2) :=
        mul_le_mul_of_nonneg_right hA2 (by positivity)
      _ ≤ A ^ 2 * (A + W) :=
        mul_le_mul_of_nonneg_left hAW (sq_nonneg A)
  have hhalf : 0 < N ^ 3 / 2 := by positivity
  have hnum : 0 ≤ W ^ 2 := sq_nonneg W
  have hdiv :
      W ^ 2 / (A ^ 2 * (A + W)) ≤
        W ^ 2 / (N ^ 3 / 2) :=
    div_le_div_of_nonneg_left hnum hhalf hprod
  dsimp [N, A, W] at hdiv ⊢
  calc
    mixedSpiderW k j ^ 2 /
        (mixedSpiderA k ^ 2 *
          (mixedSpiderA k + mixedSpiderW k j)) ≤
        mixedSpiderW k j ^ 2 / ((2 ^ k : ℚ) ^ 3 / 2) := hdiv
    _ = 2 * mixedSpiderW k j ^ 2 / (2 ^ k : ℚ) ^ 3 := by
      have hN0 : (2 ^ k : ℚ) ^ 3 ≠ 0 := by positivity
      field_simp [hN0]
end GreedyUniformity
