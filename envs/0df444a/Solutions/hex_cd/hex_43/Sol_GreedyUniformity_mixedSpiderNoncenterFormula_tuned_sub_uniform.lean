-- Prove2me | solution 1 for GreedyUniformity.mixedSpiderNoncenterFormula_tuned_sub_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:08:33.382993+00:00
-- url     : https://prove2.me/submissions/45d6f8d3-b93b-475d-b398-c9bac5e3dc3b

module
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
public import Theorems.hex_67.hex_e7.Thm_GreedyUniformity_mixedSpider_tuned_denom_eq
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_6c.hex_1c.Thm_GreedyUniformity_mixedSpiderDenom_pos
public import Theorems.hex_a8.hex_74.Thm_GreedyUniformity_mixedSpider_adj_center_inner
public import Theorems.hex_d5.hex_8e.Thm_GreedyUniformity_mixedSpider_adj_center_leaf
public import Theorems.hex_ef.hex_3f.Thm_GreedyUniformity_mixedSpider_adj_inner_center
public import Theorems.hex_7d.hex_8d.Thm_GreedyUniformity_mixedSpider_adj_inner_outer_iff
public import Theorems.hex_97.hex_c1.Thm_GreedyUniformity_mixedSpider_adj_leaf_center
public import Theorems.hex_62.hex_ba.Thm_GreedyUniformity_mixedSpider_adj_outer_inner_iff
public import Theorems.hex_dc.hex_5a.Thm_GreedyUniformity_mixedSpider_not_adj_center_outer
public import Theorems.hex_b2.hex_7b.Thm_GreedyUniformity_mixedSpider_not_adj_inner_leaf
public import Theorems.hex_a7.hex_84.Thm_GreedyUniformity_mixedSpider_not_adj_outer_leaf
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mixedSpider_adj_center_inner
attribute [local simp] GreedyUniformity.mixedSpider_adj_center_leaf
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_center
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_outer_iff
attribute [local simp] GreedyUniformity.mixedSpider_adj_leaf_center
attribute [local simp] GreedyUniformity.mixedSpider_adj_outer_inner_iff
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_center_outer
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_inner_leaf
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_outer_leaf



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) :
    mixedSpiderNoncenterFormula k (mixedSpiderTunedL k) j -
        1 / mixedSpiderA k =
      mixedSpiderW k j /
        ((2 ^ k : ℚ) * mixedSpiderA k *
          (mixedSpiderA k + mixedSpiderW k j)) := by
  have hdenNat :
      0 < mixedSpiderDenom (mixedSpiderTunedL k) j :=
    mixedSpiderDenom_pos _ _
  have hden :
      mixedSpiderA k + mixedSpiderW k j ≠ 0 := by
    rw [← mixedSpider_tuned_denom_eq hj]
    exact_mod_cast (Nat.ne_of_gt hdenNat)
  have hN : (2 ^ k : ℚ) ≠ 0 := by positivity
  have hA : mixedSpiderA k ≠ 0 := by
    unfold mixedSpiderA
    positivity
  unfold mixedSpiderNoncenterFormula
  rw [mixedSpider_tuned_denom_eq hj]
  simp only [mixedSpiderN]
  push_cast
  field_simp [hN, hA, hden]
  unfold mixedSpiderA
  ring
end GreedyUniformity
