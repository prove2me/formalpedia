-- Prove2me | solution 1 for ExoticMean.Counterexample.not_EF_of_smallIndicators
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:22:40.368963+00:00
-- url     : https://prove2.me/submissions/24c79303-47c6-48ea-a922-e27c7b12a679

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
public import Theorems.hex_c3.hex_bf.Thm_ExoticMean_Counterexample_luxemburg_le
public import Theorems.hex_9d.hex_62.Thm_ExoticMean_Counterexample_indicator_modular
public import Theorems.hex_b1.hex_aa.Thm_ExoticMean_Counterexample_indicator_inHeart

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
open Periodization
namespace ExoticMean.Counterexample
theorem _root_.solution (S : ScalarSystem)
    (hsmall : SmallIndicators S) (F : YoungFunction) : ¬ EFAdmissible S F := by
  intro hEF
  obtain ⟨C, hC, hbound⟩ := hEF 1 (by norm_num)
  let lam : ℝ := 1 / (2 * (C + 1))
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hClam : C * lam < 1 := by
    dsimp [lam]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  let K : ℝ := F.toFun (1 / lam)
  have hK : 0 ≤ K := F.nonneg _ (by positivity)
  let δ : ℝ := 1 / (K + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A, hA, hAC, hμ, hout⟩ := hsmall δ hδ
  have hmod : modular F 1 (inputIndicator A hA) lam ≤ 1 := by
    rw [indicator_modular F hA hAC lam]
    have hμK : (volume A).toReal * K ≤ 1 := by
      have hscaled := (lt_div_iff₀ (show 0 < K + 1 by linarith)).mp hμ
      have hμ0 : 0 ≤ (volume A).toReal := ENNReal.toReal_nonneg
      nlinarith
    calc
      ENNReal.ofReal ((volume A).toReal * F.toFun (1 / lam))
          ≤ ENNReal.ofReal (1 : ℝ) := ENNReal.ofReal_le_ofReal hμK
      _ = 1 := by simp
  have hlu := luxemburg_le F 1 (inputIndicator A hA) hlam hmod
  have houtbound := hbound (inputIndicator A hA) (indicator_inHeart F hA hAC)
  rw [hout, abs_one] at houtbound
  have hmul := mul_le_mul_of_nonneg_left hlu hC
  linarith
end ExoticMean.Counterexample
