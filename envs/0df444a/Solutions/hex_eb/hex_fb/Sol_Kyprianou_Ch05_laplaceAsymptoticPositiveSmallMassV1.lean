-- Prove2me | solution 1 for Kyprianou.Ch05.laplaceAsymptoticPositiveSmallMassV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:40:27.760656+00:00
-- url     : https://prove2.me/submissions/bce30a8e-0979-446e-8ed7-ad93091016b6

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Theorems.hex_8d.hex_92.Thm_Kyprianou_Ch05_exponentialTailIntegralBound
import Theorems.hex_dc.hex_0c.Thm_Kyprianou_Ch05_finiteLaplaceCompactMass
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch05_positiveLaplaceAntitoneSupported
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped Topology ENNReal NNReal
set_option autoImplicit false

/-- A normalised Laplace asymptotic at infinity gives a positive transform
and the fixed scaling ratio at twice the argument. -/
private theorem normalizedLaplaceDoubleRatioAux (F L : ℝ → ℝ) (rho : ℝ) (hL : SlowlyVaryingAtZero L)
    (h : Tendsto (fun t => F t / (t^(-rho)*L (1/t))) atTop (nhds 1)) :
    (∀ᶠ t : ℝ in atTop, 0 < F t) ∧
    Tendsto (fun t => F (2*t)/F t) atTop (nhds ((2:ℝ)^(-rho))) := by
  let D := fun t : ℝ => t^(-rho)*L (1/t)
  have hD (t : ℝ) (ht : 0 < t) : 0 < D t :=
    mul_pos (Real.rpow_pos_of_pos ht _) (hL.1 _ (one_div_pos.mpr ht))
  have hp : ∀ᶠ t : ℝ in atTop, 0 < F t := by
    filter_upwards [eventually_gt_atTop (0:ℝ),
      h.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht hh
    exact (div_pos_iff.mp hh).elim (fun p => p.1)
      (fun n => False.elim ((not_lt_of_ge (hD t ht).le) n.2))
  refine ⟨hp, ?_⟩
  have hscale : Tendsto (fun t : ℝ => 2*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hInv : Tendsto (fun t : ℝ => 1/t) atTop (nhdsWithin (0:ℝ) (Ioi 0)) :=
    by simpa only [one_div] using tendsto_inv_atTop_nhdsGT_zero
  have hslow := (hL.2 (1/2) (by norm_num)).comp hInv
  have hslow' : Tendsto (fun t : ℝ => L (1/(2*t))/L (1/t)) atTop (nhds 1) := by
    apply Tendsto.congr' _ (show Tendsto
      (fun t : ℝ => L ((1/2)*(1/t))/L (1/t)) atTop (nhds 1) from
        by simpa only [Function.comp_def, Real.rpow_zero] using hslow)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have he : (1/2:ℝ)*(1/t) = 1/(2*t) := by field_simp
    rw [he]
  have hsc := h.comp hscale
  have hlim := (hsc.div h (by norm_num : (1:ℝ) ≠ 0)).mul
    (hslow'.const_mul ((2:ℝ)^(-rho)))
  apply Tendsto.congr' _ (show Tendsto
    (fun t : ℝ => ((F (2*t)/D (2*t))/(F t/D t)) *
      ((2:ℝ)^(-rho)*(L (1/(2*t))/L (1/t))))
    atTop (nhds ((2:ℝ)^(-rho))) from
      by simpa only [D, Function.comp_def, Pi.div_apply, div_self (by norm_num : (1:ℝ) ≠ 0),
        mul_one, one_mul] using hlim)
  filter_upwards [eventually_gt_atTop (0:ℝ), hp] with t ht hFt
  dsimp [D]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.le]
  field_simp [ne_of_gt hFt, ne_of_gt (Real.rpow_pos_of_pos ht (-rho)),
    ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (-rho)),
    ne_of_gt (hL.1 _ (one_div_pos.mpr ht)),
    ne_of_gt (hL.1 _ (one_div_pos.mpr (by positivity : 0 < 2*t)))]
  have h1 := ne_of_gt (hL.1 _ (one_div_pos.mpr ht))
  have h2 := ne_of_gt (hL.1 _ (one_div_pos.mpr (by positivity : 0 < 2*t)))
  field_simp [h1, h2]

/-- A positive power-law Laplace asymptotic rules out a gap between zero
and the support of the measure. -/
theorem solution (U : Measure ℝ) (L : ℝ → ℝ) (rho s : ℝ)
    (hL : SlowlyVaryingAtZero L) (hs : 0 < s)
    (hSupport : U (Iio 0) = 0) (hf : positiveLaplace U s < ⊤)
    (h : Tendsto (fun t => (positiveLaplace U t).toReal /
      (t^(-rho)*L (1/t))) atTop (nhds 1)) :
    0 < (U (Icc 0 (1/2:ℝ))).toReal := by
  obtain ⟨hp, hRatio⟩ := normalizedLaplaceDoubleRatioAux
    (fun t => (positiveLaplace U t).toReal) L rho hL h
  by_contra! hn
  have hm : U (Icc 0 (1/2:ℝ)) = 0 := by
    have hfin := finiteLaplaceCompactMass U s hs hf (1/2)
    by_contra hne
    exact (not_lt_of_ge hn) (ENNReal.toReal_pos hne hfin.ne)
  have h0 : U (Iic (1/2:ℝ)) = 0 := by
    have hsub : Iic (1/2:ℝ) ⊆ Iio 0 ∪ Icc 0 (1/2:ℝ) := by
      intro z hz
      by_cases hneg : z < 0
      · exact Or.inl hneg
      · exact Or.inr ⟨le_of_not_gt hneg, hz⟩
    apply le_antisymm _ bot_le
    calc
      _ ≤ U (Iio 0 ∪ Icc 0 (1/2:ℝ)) := measure_mono hsub
      _ ≤ U (Iio 0) + U (Icc 0 (1/2:ℝ)) := measure_union_le _ _
      _ = 0 := by rw [hSupport, hm, zero_add]
  have hbound : ∀ᶠ t in atTop, (positiveLaplace U (2*t)).toReal /
      (positiveLaplace U t).toReal ≤ Real.exp (-t/2) := by
    filter_upwards [eventually_ge_atTop s, hp] with t ht hpt
    have ht0 : 0 < t := hs.trans_le ht
    have hft : positiveLaplace U t < ⊤ :=
      (positiveLaplaceAntitoneSupported U hSupport ht).trans_lt hf
    have htail : positiveLaplace U (2*t) =
        ∫⁻ z in Ioi (1/2:ℝ), ENNReal.ofReal (Real.exp (-(2*t)*z)) ∂U := by
      have hzero : U.restrict (Iic (1/2:ℝ)) = 0 := Measure.restrict_eq_zero.mpr h0
      have heq := lintegral_add_compl (μ := U)
        (fun z : ℝ => ENNReal.ofReal (Real.exp (-(2*t)*z)))
        (measurableSet_Iic : MeasurableSet (Iic (1/2:ℝ)))
      rw [hzero, lintegral_zero_measure, zero_add, compl_Iic] at heq
      exact heq.symm
    rw [htail]
    have hB := exponentialTailIntegralBound U (2*t) t (1/2) (by linarith)
    have hBfin : ENNReal.ofReal (Real.exp (-(2*t-t)*(1/2))) *
        positiveLaplace U t ≠ ⊤ := ENNReal.mul_ne_top (by simp) hft.ne
    have hBreal := ENNReal.toReal_mono hBfin hB
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hBreal
    have harg : -(2*t-t)*(1/2) = -t/2 := by ring
    rw [harg] at hBreal
    exact (div_le_iff₀ hpt).mpr hBreal
  have hExp : Tendsto (fun t : ℝ => Real.exp (-t/2)) atTop (nhds 0) := by
    apply Real.tendsto_exp_atBot.comp
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [eventually_ge_atTop (-2*b)] with t ht
    linarith
  have hle := le_of_tendsto_of_tendsto hRatio hExp hbound
  exact (not_le_of_gt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (-rho))) hle
