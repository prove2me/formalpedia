-- Prove2me | solution 1 for TDudley.dudley_analytical_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:06:53.147271+00:00
-- url     : https://prove2.me/submissions/a3731208-8838-40ea-96c8-21589cc030d6

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
set_option maxHeartbeats 0
namespace TDudley
theorem _root_.solution
  {f : ℝ → ℝ}
  {D : ℝ} (hD : 0 < D)
  (hf_antitone : AntitoneOn f (Set.Icc 0 D))
  (L : ℕ) :
  ∑ k ∈ Finset.range L, 2 * D * 2 ^ (-(k : ℝ)) * f (D * 2 ^ (-(k + 1 : ℝ))) ≤
  8 * ∫ x in Set.Icc (D * 2 ^ (-(L + 1 : ℝ))) (D * 2 ^ (-1 : ℝ)), f x := by
    induction' L with L ih;
    · norm_num;
    · 
      have h_split : ∫ x in (Icc (D * 2 ^ (-(L + 2) : ℝ)) (D * 2 ^ (-1 : ℝ))), f x = (∫ x in (Icc (D * 2 ^ (-(L + 2) : ℝ)) (D * 2 ^ (-(L + 1) : ℝ))), f x) + (∫ x in (Icc (D * 2 ^ (-(L + 1) : ℝ)) (D * 2 ^ (-1 : ℝ))), f x) := by
        rw [ MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.setIntegral_union ] <;> norm_num;
        · rw [ Set.Ioc_union_Ioc_eq_Ioc ] <;> norm_num [ Real.rpow_add, Real.rpow_neg ];
          · exact mul_le_mul_of_nonneg_left ( mul_le_mul_of_nonneg_right ( by norm_num ) ( by positivity ) ) hD.le;
          · exact mul_le_mul_of_nonneg_left ( mul_le_of_le_one_right ( by norm_num ) ( inv_le_one_of_one_le₀ ( one_le_pow₀ ( by norm_num ) ) ) ) hD.le;
        · refine' MeasureTheory.IntegrableOn.mono_set _ _;
          exact Set.Icc 0 D;
          · exact ( hf_antitone.integrableOn_isCompact ( CompactIccSpace.isCompact_Icc ) );
          · exact fun x hx => ⟨ le_trans ( by positivity ) hx.1.le, le_trans hx.2 ( by exact mul_le_of_le_one_right hD.le ( by rw [ Real.rpow_le_one_iff_of_pos ] <;> norm_num ; linarith ) ) ⟩;
        · refine' MeasureTheory.IntegrableOn.mono_set _ ( Set.Ioc_subset_Icc_self );
          refine' MeasureTheory.IntegrableOn.mono_set _ _;
          exact Set.Icc 0 D;
          · exact ( hf_antitone.integrableOn_isCompact ( CompactIccSpace.isCompact_Icc ) );
          · exact Set.Icc_subset_Icc ( by positivity ) ( by nlinarith [ Real.rpow_pos_of_pos zero_lt_two ( -1 + -L : ℝ ) ] );
      
      have h_integral_bound : ∫ x in (Icc (D * 2 ^ (-(L + 2) : ℝ)) (D * 2 ^ (-(L + 1) : ℝ))), f x ≥ (D * 2 ^ (-(L + 1) : ℝ) - D * 2 ^ (-(L + 2) : ℝ)) * f (D * 2 ^ (-(L + 1) : ℝ)) := by
        have h_integral_bound : ∫ x in (Icc (D * 2 ^ (-(L + 2) : ℝ)) (D * 2 ^ (-(L + 1) : ℝ))), f x ≥ ∫ x in (Icc (D * 2 ^ (-(L + 2) : ℝ)) (D * 2 ^ (-(L + 1) : ℝ))), f (D * 2 ^ (-(L + 1) : ℝ)) := by
          refine' MeasureTheory.setIntegral_mono_on _ _ _ _ <;> norm_num;
          · refine' ( hf_antitone.integrableOn_isCompact _ ) |> fun h => h.mono_set _;
            · exact CompactIccSpace.isCompact_Icc;
            · exact Set.Icc_subset_Icc ( by positivity ) ( by exact mul_le_of_le_one_right hD.le ( by rw [ Real.rpow_le_one_iff_of_pos ] <;> norm_num ; linarith ) );
          · intro x hx₁ hx₂; refine' hf_antitone _ _ _ <;> norm_num [ Real.rpow_add, Real.rpow_neg ] at * <;> try nlinarith [ Real.rpow_pos_of_pos zero_lt_two ( -1 + -L : ℝ ), Real.rpow_pos_of_pos zero_lt_two ( -2 + -L : ℝ ) ] ;
            · constructor <;> nlinarith [ inv_pos.mpr ( pow_pos ( zero_lt_two' ℝ ) L ), mul_inv_cancel₀ ( ne_of_gt ( pow_pos ( zero_lt_two' ℝ ) L ) ), pow_le_pow_right₀ ( by norm_num : ( 1 : ℝ ) ≤ 2 ) ( show L ≥ 0 by norm_num ) ];
            · exact ⟨ hD.le, mul_le_of_le_one_right hD.le ( by linarith [ inv_le_one_of_one_le₀ ( one_le_pow₀ ( by norm_num : ( 1 : ℝ ) ≤ 2 ) : ( 1 : ℝ ) ≤ 2 ^ L ) ] ) ⟩;
        convert h_integral_bound using 1 ; norm_num [ Real.rpow_add, Real.rpow_neg ] ; ring_nf;
        exact Or.inl ( mul_le_mul_of_nonneg_left ( by norm_num ) ( by positivity ) );
      norm_num [ Finset.sum_range_succ, Real.rpow_add, Real.rpow_neg ] at * ; ring_nf at * ; linarith!;
end TDudley
