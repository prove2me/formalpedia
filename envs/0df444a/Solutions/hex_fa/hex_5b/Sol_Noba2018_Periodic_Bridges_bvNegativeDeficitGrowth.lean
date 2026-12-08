-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.bvNegativeDeficitGrowth
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:15:36.665721+00:00
-- url     : https://prove2.me/submissions/38857472-688b-4f0c-87c5-d1aeb48328c4

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_fe.hex_d1.Thm_AvramDividend_Classical_chat07_bv_negative_jump_min_abs_integrable
import Theorems.hex_45.hex_a8.Thm_AvramDividend_Classical_negative_levy_restricted_real_deficit_tendsto_atTop
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hBV : L.BoundedVariation) (hν : L.ν (Iio (0 : ℝ)) = ⊤) :
    let N := fun θ : ℝ => ∫ y in Iio (0 : ℝ), (1-Real.exp (θ*y)) ∂L.ν
    MonotoneOn N (Ici 0) ∧ Tendsto N atTop atTop := by
  let S := Iio (0 : ℝ)
  let F (θ y : ℝ) := 1-Real.exp (θ*y)
  let N (θ : ℝ) := ∫ y in S, F θ y ∂L.ν
  have intF (θ : ℝ) (hθ : 0 ≤ θ) : IntegrableOn (F θ) S L.ν := by
    have H := (chat07_bv_negative_jump_min_abs_integrable L hBV).const_mul (max 1 θ)
    refine H.mono' (by dsimp [F]; fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ := L.ν) (measurableSet_Iio (a:=(0:ℝ)))] with y hy
    have hy' : y < 0 := hy
    have hθy := mul_nonpos_of_nonneg_of_nonpos hθ hy'.le
    have h0 : 0 ≤ F θ y := sub_nonneg.mpr (Real.exp_le_one_iff.mpr hθy)
    rw [Real.norm_eq_abs,abs_of_nonneg h0]
    change 1-Real.exp (θ*y) ≤ max 1 θ * min 1 |y|
    rcases le_or_gt 1 |y| with h|h
    · rw [min_eq_left h,mul_one]
      linarith [Real.exp_nonneg (θ*y),le_max_left (1:ℝ) θ]
    · rw [min_eq_right h.le,abs_of_neg hy']
      have hB := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) θ) (neg_nonneg.mpr hy'.le)
      linarith [Real.add_one_le_exp (θ*y),hB]
  have hN : MonotoneOn N (Ici 0) := by
    intro s hs t ht hst
    apply setIntegral_mono_on (intF s hs) (intF t ht) measurableSet_Iio
    intro y hy
    have hy' : y < 0 := hy
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hst hy'.le)
    dsimp [F]
    linarith
  have hNat : Tendsto (fun n : ℕ => N (n : ℝ)) atTop atTop :=
    negative_levy_restricted_real_deficit_tendsto_atTop L.ν hν
      (fun n => intF _ (by positivity))
  refine ⟨hN,tendsto_atTop.2 fun z => ?_⟩
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((tendsto_atTop.1 hNat) z)
  filter_upwards [eventually_ge_atTop (n : ℝ)] with θ hθ
  exact (hn n le_rfl).trans (hN (mem_Ici.mpr (by positivity)) (mem_Ici.mpr ((Nat.cast_nonneg n).trans hθ)) hθ)
