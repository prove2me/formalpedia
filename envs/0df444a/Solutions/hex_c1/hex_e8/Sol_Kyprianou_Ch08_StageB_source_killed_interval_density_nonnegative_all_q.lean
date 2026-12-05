-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_killed_interval_density_nonnegative_all_q
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:34:01.094946+00:00
-- url     : https://prove2.me/submissions/d7ce8850-f7ea-4e1d-a516-fd633f14a7c0

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_9d.hex_54.Thm_Kyprianou_Ch08_StageB_source_result8_3_v2
import Theorems.hex_27.hex_62.Thm_Kyprianou_Ch08_StageB_p2m87_qpos_interval_density_nonneg
import Theorems.hex_dc.hex_16.Thm_Kyprianou_Ch08_StageB_qzero_scale_denominator_positive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem solution (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (q r b y : ℝ) (hq : 0 ≤ q) (hb : 0 < b) (hr : 0 ≤ r) (hrb : r ≤ b) (hy : y ∈ Icc 0 b) :
    0 ≤ killedIntervalDensity (W q) b r y := by
  by_cases hqpos : 0 < q
  · exact p2m87_qpos_interval_density_nonneg Ω P D ψ W hψ hW q b r y hqpos hb hr hrb hy.1 hy.2
  have heq : q = 0 := le_antisymm (le_of_not_gt hqpos) hq
  subst q
  let δ := fun n : ℕ => ((n : ℝ) + 1)⁻¹
  have hδ (n : ℕ) : 0 < δ n := by positivity
  have htδ : Tendsto δ atTop (𝓝 (0 : ℝ)) := by
    simpa only [δ,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hδW (z : ℝ) : Tendsto (fun n => W (δ n) z) atTop (𝓝 (W 0 z)) := by
    by_cases hz : 0 ≤ z
    · obtain ⟨F,hF,hval⟩ := source_result8_3_v2 ψ W hW z hz
      have hcomp : Continuous (fun q : ℝ => (F (q : ℂ)).re) :=
        Complex.continuous_re.comp (hF.continuous.comp Complex.continuous_ofReal)
      have hlim := (hcomp.continuousAt (x := (0 : ℝ))).tendsto.comp htδ
      have h0 : (F ((0 : ℝ) : ℂ)).re = W 0 z := by rw [hval 0 le_rfl, Complex.ofReal_re]
      have hN (n : ℕ) : (F (δ n : ℂ)).re = W (δ n) z := by
        rw [hval _ (hδ n).le, Complex.ofReal_re]
      simpa only [Function.comp_def,h0,hN] using hlim
    · have hrz : z < 0 := lt_of_not_ge hz
      have hZero (s : ℝ) (hs : 0 ≤ s) : W s z = 0 := (hW s hs).2.1 z hrz
      simp only [hZero 0 le_rfl, fun n => hZero (δ n) (hδ n).le]
      exact tendsto_const_nhds
  have hWb := qzero_scale_denominator_positive Ω P D ψ W hψ hW b hb
  have ht := (((hδW r).mul (hδW (b-y))).div (hδW b) hWb.ne').sub (hδW (r-y))
  apply ge_of_tendsto ht
  exact Filter.Eventually.of_forall fun n =>
    p2m87_qpos_interval_density_nonneg Ω P D ψ W hψ hW (δ n) b r y (hδ n) hb hr hrb hy.1 hy.2
