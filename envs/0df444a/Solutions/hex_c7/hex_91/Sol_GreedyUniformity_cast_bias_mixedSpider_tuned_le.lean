-- Prove2me | solution 1 for GreedyUniformity.cast_bias_mixedSpider_tuned_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:45:29.938771+00:00
-- url     : https://prove2.me/submissions/133f84e9-3d59-4d63-b11f-27b5446ceb6c

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Theorems.hex_ad.hex_68.Thm_GreedyUniformity_bias_mixedSpider_tuned_le_moments
public import Theorems.hex_1c.hex_1f.Thm_GreedyUniformity_cast_binomialAverageQ_abs_W
public import Theorems.hex_3f.hex_c9.Thm_GreedyUniformity_mixedSpider_absMoment_average_le_sqrt


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k : ℕ} (hk : 0 < k) :
    ((bias (mixedSpider k (mixedSpiderTunedL k)) : ℚ) : ℝ) ≤
      (k : ℝ) / (2 ^ k : ℝ) ^ 3 +
        Real.sqrt (k : ℝ) / (2 ^ k : ℝ) ^ 2 := by
  have hq := bias_mixedSpider_tuned_le_moments hk
  have hr0 :
      ((bias (mixedSpider k (mixedSpiderTunedL k)) : ℚ) : ℝ) ≤
        (((k : ℚ) / (2 ^ k : ℚ) ^ 3 +
          binomialAverageQ k (fun j => |mixedSpiderW k j|) /
            (2 ^ k : ℚ) ^ 2 : ℚ) : ℝ) := by
    exact_mod_cast hq
  have hr := hr0
  push_cast at hr
  rw [cast_binomialAverageQ_abs_W] at hr
  have habs := mixedSpider_absMoment_average_le_sqrt k
  calc
    ((bias (mixedSpider k (mixedSpiderTunedL k)) : ℚ) : ℝ) ≤
        (k : ℝ) / (2 ^ k : ℝ) ^ 3 +
          (mixedSpiderAbsMomentSum k / (2 ^ k : ℝ)) /
            (2 ^ k : ℝ) ^ 2 := hr
    _ ≤ (k : ℝ) / (2 ^ k : ℝ) ^ 3 +
        Real.sqrt (k : ℝ) / (2 ^ k : ℝ) ^ 2 := by
          gcongr
end GreedyUniformity
