-- Prove2me | solution 1 for Noba2018.Periodic.levyDensityExponentReduced
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:02:28.648075+00:00
-- url     : https://prove2.me/submissions/a35adce5-155f-4021-a9b7-9598fc4699ed

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Theorems.hex_27.hex_ba.Thm_AvramDividend_Classical_exp_compensated_jump_min_sq_bound
import Theorems.hex_d1.hex_1b.Thm_Noba2018_Periodic_reflectLevyDensity

open Noba2018.Periodic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- The actual Lévy density integrates at large jumps. The drift and truncation
terms cancel in the precise positive-root divided difference; only the
nonnegative reflected compensated kernel and Gaussian term remain. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (π : ℝ → ℝ) (hπ : KLP2012.LevyDensity L π) (a : ℝ) (ha : 0 < a) :
    IntegrableOn π (Ioi 1) ∧
    ∀ s > 0, s ≠ a →
      let K (j : ℝ) := (Real.exp (-s*j)-Real.exp (-a*j))/(s-a)+(1-Real.exp (-a*j))/a
      IntegrableOn (fun j => K j*π j) (Ioi 0) ∧
      (L.ψ s-L.ψ a)/(s-a) = L.ψ a/a+(L.σ^2/2)*s+∫ j in Ioi (0 : ℝ), K j*π j := by
  let ν := L.ν.restrict (Iio (0 : ℝ))
  let M (y : ℝ) := min 1 (y^2)
  have hMnn (y : ℝ) : 0 ≤ M y := by unfold M; positivity
  have hM : Integrable M ν := by
    have hC : Continuous M := by unfold M; fun_prop
    refine ⟨hC.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hMnn)).2 ?_⟩
    exact (lintegral_mono_fn' Measure.restrict_le_self (fun _ => le_rfl)).trans_lt L.ν_integrable
  have hπtail : IntegrableOn π (Ioi 1) := by
    have hi := (reflectLevyDensity L π hπ M).1.mp hM
    have hI : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
    refine (hi.mono_set hI).congr_fun ?_ measurableSet_Ioi
    intro j hj
    have hj' : 1 < j := hj
    have hm : 1 ≤ (-j)^2 := by nlinarith [sq_nonneg (j-1)]
    simp [M,min_eq_left hm]
  refine ⟨hπtail,?_⟩
  intro s hs hsa
  let K (j : ℝ) := (Real.exp (-s*j)-Real.exp (-a*j))/(s-a)+(1-Real.exp (-a*j))/a
  let J (v y : ℝ) := Real.exp (v*y)-1-v*y*(Ioo (-1:ℝ) 1).indicator 1 y
  have hJ (v : ℝ) (hv : 0 ≤ v) : Integrable (J v) ν := by
    have hmI : Measurable ((Ioo (-1:ℝ) 1).indicator (fun _ : ℝ => (1:ℝ))) :=
      measurable_const.indicator measurableSet_Ioo
    have hJm : Measurable (J v) := by unfold J; fun_prop
    obtain ⟨C,_,hC⟩ := exp_compensated_jump_min_sq_bound v hv
    refine (hM.const_mul C).mono' hJm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := L.ν) (measurableSet_Iio (a := (0:ℝ)))] with y hy
    exact hC y hy
  let Q (y : ℝ) := (J s y-J a y)/(s-a)-J a y/a
  have hQ : Integrable Q ν := ((hJ s hs.le).sub (hJ a ha.le)).div_const _ |>.sub ((hJ a ha.le).div_const _)
  have hK (j : ℝ) : Q (-j) = K j := by
    unfold Q J K
    have he (v : ℝ) : v*(-j) = -v*j := by ring
    simp only [he]
    field_simp [ha.ne',sub_ne_zero.mpr hsa] <;> ring
  have ⟨hInt,hEq⟩ := reflectLevyDensity L π hπ Q
  have hKInt : IntegrableOn (fun j => K j*π j) (Ioi 0) := by
    simpa only [hK] using hInt.mp hQ
  refine ⟨hKInt,?_⟩
  have hQEq : (∫ y, Q y ∂ν) = ((∫ y, J s y ∂ν)-(∫ y, J a y ∂ν))/(s-a) - (∫ y, J a y ∂ν)/a := by
    unfold Q
    have hI : Integrable (fun y => J s y-J a y) ν := (hJ s hs.le).sub (hJ a ha.le)
    rw [integral_sub (hI.div_const _) ((hJ a ha.le).div_const _),
      integral_div, integral_div, integral_sub (hJ s hs.le) (hJ a ha.le)]
  have hKQ : (∫ y, Q y ∂ν) = ∫ j in Ioi (0 : ℝ), K j*π j := by simpa only [hK] using hEq
  rw [← hKQ,hQEq]
  unfold SpectrallyNegativeLevy.ψ laplaceExponent
  change (L.c*s+L.σ^2*s^2/2+(∫ y,J s y ∂ν) -
    (L.c*a+L.σ^2*a^2/2+(∫ y,J a y ∂ν)))/(s-a) =
    (L.c*a+L.σ^2*a^2/2+(∫ y,J a y ∂ν))/a+(L.σ^2/2)*s+_
  field_simp [ha.ne',sub_ne_zero.mpr hsa] <;> ring

