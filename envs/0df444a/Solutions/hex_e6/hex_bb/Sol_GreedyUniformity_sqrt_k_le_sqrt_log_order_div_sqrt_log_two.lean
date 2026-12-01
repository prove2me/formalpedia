-- Prove2me | solution 1 for GreedyUniformity.sqrt_k_le_sqrt_log_order_div_sqrt_log_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:41:58.313475+00:00
-- url     : https://prove2.me/submissions/9d4dce4e-380f-4096-b124-79ba3d9b8edc

module
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Definitions.hex_bb.hex_65.Def_GreedyUniformity_MixedSpiderOrderAsymptotic
public import Theorems.hex_c8.hex_c4.Thm_GreedyUniformity_two_pow_le_mixedSpiderTunedOrder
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
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k : ℕ} (hk : 0 < k) :
    Real.sqrt (k : ℝ) ≤
      Real.sqrt (Real.log (mixedSpiderTunedOrder k : ℝ)) /
        Real.sqrt (Real.log 2) := by
  have hNpos : 0 < (2 ^ k : ℝ) := by positivity
  have hnpos : 0 < (mixedSpiderTunedOrder k : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt (lt_of_lt_of_le
      (pow_pos (by omega : 0 < (2 : ℕ)) k)
      (two_pow_le_mixedSpiderTunedOrder k))
  have hNle :
      (2 ^ k : ℝ) ≤ (mixedSpiderTunedOrder k : ℝ) := by
    exact_mod_cast two_pow_le_mixedSpiderTunedOrder k
  have hlogle :
      Real.log (2 ^ k : ℝ) ≤
        Real.log (mixedSpiderTunedOrder k : ℝ) :=
    Real.strictMonoOn_log.monotoneOn hNpos hnpos hNle
  have hlogpow :
      Real.log (2 ^ k : ℝ) = (k : ℝ) * Real.log 2 := by
    simpa using Real.log_pow (2 : ℝ) k
  rw [hlogpow] at hlogle
  have hlog2 : 0 < Real.log (2 : ℝ) :=
    Real.log_pos (by norm_num)
  have hsqrt2 : 0 < Real.sqrt (Real.log 2) := by positivity
  have hsqrtle :
      Real.sqrt ((k : ℝ) * Real.log 2) ≤
        Real.sqrt (Real.log (mixedSpiderTunedOrder k : ℝ)) :=
    Real.sqrt_le_sqrt hlogle
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  rw [Real.sqrt_mul hk0] at hsqrtle
  exact (le_div_iff₀ hsqrt2).2 hsqrtle
end GreedyUniformity
