-- Prove2me | solution 1 for Noba2018.Periodic.gaussianExponentAsymptotics
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:06.343669+00:00
-- url     : https://prove2.me/submissions/efd54aba-d28f-482d-a5a3-5e6c4180cfa9

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Theorems.hex_46.hex_b5.Thm_Noba2018_Periodic_levyExponentSplitAtMinusOne
import Theorems.hex_e2.hex_f5.Thm_Noba2018_Periodic_smallCompensatedJumpLimits

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- At large positive parameters the Lévy exponent has quadratic coefficient
σ²/2, and the next normalization converges to the infinitesimal drift or
diverges according to the actual small negative-jump first moment. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) :
    let J := ∫⁻ z in Ioo (-1 : ℝ) 0, ENNReal.ofReal |z| ∂L.ν
    let D (s : ℝ) := (L.ψ s-(L.σ^2/2)*s^2)/s
    Tendsto (fun s : ℝ => L.ψ s/s^2) atTop (𝓝 (L.σ^2/2)) ∧
    (J < ⊤ → Tendsto D atTop (𝓝 L.drift)) ∧
    (J = ⊤ → Tendsto D atTop atTop) := by
  dsimp only
  let S := (L.ν.restrict (Ioo (-1 : ℝ) 0))
  let B := (L.ν.restrict (Iic (-1 : ℝ)))
  let K (s z : ℝ) := Real.exp (s*z)-1-s*z
  let Q (s : ℝ) := ∫ z, K s z/s^2 ∂S
  let U (s : ℝ) := ∫ z, K s z/s ∂S
  let T (s : ℝ) := ∫ z, (Real.exp (s*z)-1)/s ∂B
  let R (s : ℝ) := (L.ψ s-(L.σ^2/2)*s^2)/s
  let J := ∫⁻ z, ENNReal.ofReal |z| ∂S
  obtain ⟨hB,hS,hSplit⟩ := levyExponentSplitAtMinusOne L
  letI : IsFiniteMeasure B := hB
  have hSn : ∀ᵐ z ∂S, z < 0 :=
    (ae_restrict_mem (μ := L.ν) (measurableSet_Ioo (a := (-1 : ℝ)) (b := 0))).mono (fun z hz => hz.2)
  have hBn : ∀ᵐ z ∂B, z ≤ -1 := ae_restrict_mem measurableSet_Iic
  obtain ⟨hQ,hUfin,hUtop⟩ := smallCompensatedJumpLimits S hSn hS
  have hInv : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hs : ∀ᶠ s in atTop, (1 : ℝ) ≤ s := eventually_ge_atTop 1
  have hT : Tendsto T atTop (𝓝 0) := by
    have H : Tendsto T atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂B)) := by
      unfold T
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ (integrable_const 1) ?_
      · exact Eventually.of_forall fun s => (by fun_prop :
          Continuous (fun z : ℝ => (Real.exp (s*z)-1)/s)).aestronglyMeasurable
      · filter_upwards [hs] with s h1
        filter_upwards [hBn] with z hz
        have s0 : 0 < s := zero_lt_one.trans_le h1
        have hE := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos s0.le (by linarith))
        rw [norm_div,Real.norm_of_nonneg s0.le,Real.norm_of_nonpos (sub_nonpos.mpr hE)]
        exact (div_le_one₀ s0).2 (by linarith [Real.exp_pos (s*z)])
      · filter_upwards [hBn] with z hz
        have hE := Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg (by linarith : z < 0)
          (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop))
        simpa only [Function.comp_apply,id_eq,div_eq_mul_inv,mul_zero] using (hE.sub_const 1).mul hInv
    simpa only [integral_zero] using H
  have hR : R =ᶠ[atTop] fun s : ℝ => L.c+U s+T s := by
    filter_upwards [hs] with s hs'
    have hne : s ≠ 0 := (zero_lt_one.trans_le hs').ne'
    have H := hSplit s (zero_le_one.trans hs')
    change L.ψ s = L.c*s+(L.σ^2/2)*s^2+(∫ z, K s z ∂S)+∫ z, Real.exp (s*z)-1 ∂B at H
    unfold R U T
    rw [H,integral_div,integral_div]
    field_simp [hne] <;> ring
  have hQuad : (fun s : ℝ => L.ψ s/s^2) =ᶠ[atTop]
      fun s => L.σ^2/2+L.c*s⁻¹+Q s+T s*s⁻¹ := by
    filter_upwards [hs] with s hs'
    have hne : s ≠ 0 := (zero_lt_one.trans_le hs').ne'
    have H := hSplit s (zero_le_one.trans hs')
    change L.ψ s = L.c*s+(L.σ^2/2)*s^2+(∫ z, K s z ∂S)+∫ z, Real.exp (s*z)-1 ∂B at H
    rw [H]
    unfold Q T
    rw [integral_div,integral_div]
    field_simp [hne] <;> ring
  refine ⟨?_,?_,?_⟩
  · have H := (((hInv.const_mul L.c).const_add (L.σ^2/2)).add hQ).add (hT.mul hInv)
    have hlim : Tendsto (fun s : ℝ => L.σ^2/2+L.c*s⁻¹+Q s+T s*s⁻¹)
        atTop (𝓝 (L.σ^2/2)) := by simpa only [mul_zero,add_zero] using H
    exact hlim.congr' hQuad.symm
  · intro hJ
    have hU := hUfin hJ
    have eqDrift : L.c+(∫ z, |z| ∂S) = L.drift := by
      unfold SpectrallyNegativeLevy.drift
      rw [sub_eq_add_neg, ← integral_neg]
      congr 1
      apply integral_congr_ae
      filter_upwards [hSn] with z hz
      exact abs_of_neg hz
    have H := ((hU.const_add L.c).add hT)
    rw [add_zero,eqDrift] at H
    exact H.congr' hR.symm
  · intro hJ
    have hU₀ := tendsto_atTop_add_const_left atTop L.c (hUtop hJ)
    have H := hU₀.atTop_add hT
    exact H.congr' hR.symm

#print axioms solution
