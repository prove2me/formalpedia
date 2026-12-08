-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_infinite_mean_surviving_terminal_loss
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:58:35.928149+00:00
-- url     : https://prove2.me/submissions/ba1f434f-4956-467f-bc4f-e51b579071a1

import Theorems.hex_ce.hex_d2.Thm_LoeffenRenaud2010_Bridges_actual_universe_nonnegative_compensation
import Theorems.hex_fd.hex_ab.Thm_LoeffenRenaud2010_Bridges_actual_predictable_pre_reserve_geometry
import Theorems.hex_93.hex_e1.Thm_LoeffenRenaud2010_Bridges_actual_predictable_bounded_exposure
import Theorems.hex_61.hex_7d.Thm_LoeffenRenaud2010_Bridges_positive_bounded_pre_ruin_exposure
import Theorems.hex_a9.hex_43.Thm_LoeffenRenaud2010_Bridges_actual_exposure_pathwise_loss_bound
import Theorems.hex_cc.hex_14.Thm_LoeffenRenaud2010_Bridges_infinite_first_moment_far_tail
import Theorems.hex_6c.hex_ce.Thm_LoeffenRenaud2010_Bridges_infinite_marked_exposure_loss
import Theorems.hex_10.hex_c2.Thm_LoeffenRenaud2010_Bridges_negative_jump_measure_sigma_finite
import Theorems.hex_70.hex_94.Thm_LoeffenRenaud2010_Bridges_actual_shifted_finite_levy_tail
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x q S K : ℝ) (hq : 0 ≤ q) (hK : 0 < K)
    (hm : ¬ LoeffenRenaud2010.finiteMean X.ν) (D : ℝ≥0 → Ω → ℝ)
    (hD : LoeffenRenaud2010.admissible X x D)
    (hSurv : 0 < P {w | 0 < ruinTime X x D w}) :
    (∫⁻ w, ENNReal.ofReal (-LoeffenRenaud2010.discountedTerminal X q x S K D w) ∂P)=⊤ := by
  letI : IsProbabilityMeasure P := X.isProbability
  have hfar (δ : ℝ) (hδ : 0 < δ) : X.ν (Iic (-δ)) < ⊤ := by
    let μ := X.ν.restrict (Iio (-(δ/2)))
    have hh := (LoeffenRenaud2010.Bridges.actual_shifted_finite_levy_tail X.ν (δ/2)
      (by positivity) X.ν_integrable).1
    change (μ.map (fun y => y+δ/2)) univ < ⊤ at hh
    have hmap : Measurable (fun y : ℝ => y+δ/2) := measurable_id.add_const _
    rw [Measure.map_apply hmap MeasurableSet.univ,preimage_univ,
      show μ univ=X.ν (Iio (-(δ/2))) from Measure.restrict_apply_univ _] at hh
    exact (measure_mono (show Iic (-δ) ⊆ Iio (-(δ/2)) from
      fun t ht => (mem_Iic.mp ht).trans_lt (by linarith))).trans_lt hh
  letI : SigmaFinite X.ν := LoeffenRenaud2010.Bridges.negative_jump_measure_sigma_finite X.ν X.ν_Ici
    (fun δ hd _ => hfar δ hd)
  let Z := fun p : ℝ≥0 × Ω => Function.leftLim (fun u => x+X.X u p.2-rightLimit D u p.2) p.1
  have hZ (t : ℝ≥0) (w : Ω) (ht : 0 < t) (hR : (t : ℝ≥0∞) ≤ ruinTime X x D w) : 0 ≤ Z (t,w) :=
    (LoeffenRenaud2010.Bridges.actual_predictable_pre_reserve_geometry X x D hD.1.1 w t ht hR).2
  obtain ⟨n,hEpos⟩ := LoeffenRenaud2010.Bridges.positive_bounded_pre_ruin_exposure P
    (ruinTime X x D) Z hZ hSurv
  let M := (n : ℝ)
  have hM : 0 ≤ M := by positivity
  let E := {p : ℝ≥0 × Ω | 0 < p.1 ∧ p.1 ≤ 1 ∧ (p.1 : ℝ≥0∞) ≤ ruinTime X x D p.2 ∧ 0 ≤ Z p ∧ Z p ≤ M}
  have hE := LoeffenRenaud2010.Bridges.actual_predictable_bounded_exposure X x M hM D hD.1.1
  let R := 2*(M+max (S/K) 0)+1
  let c := Real.exp (-q)*(K/2)
  have hR : 1 ≤ R := by dsimp [R]; linarith [le_max_right (S/K) 0]
  have hc : 0 < c := by dsimp [c]; positivity
  let f := E.indicator (fun _ => (1 : ℝ≥0∞))
  let g := (Iic (-R)).indicator (fun y => ENNReal.ofReal (c*(-y)))
  let V := X.ν.restrict (Iio (0 : ℝ))
  have hgMeas : Measurable g :=
    (((measurable_const.mul measurable_id.neg)).ennreal_ofReal).indicator measurableSet_Iic
  have hgi : (∫⁻ y, g y ∂V)=⊤ := by
    have hh := LoeffenRenaud2010.Bridges.infinite_first_moment_far_tail X.ν hm (hfar 1 zero_lt_one) R hR
    have hsub : Iic (-R) ⊆ Iio (0 : ℝ) := fun y hy => (mem_Iic.mp hy).trans_lt (by linarith)
    change (∫⁻ y, (Iic (-R)).indicator (fun t => ENNReal.ofReal (c*(-t))) y ∂V)=⊤
    rw [lintegral_indicator measurableSet_Iic,show V.restrict (Iic (-R))=X.ν.restrict (Iic (-R)) by
      exact Measure.restrict_restrict_of_subset hsub]
    simp_rw [ENNReal.ofReal_mul hc.le]
    have hMeas : Measurable (fun t : ℝ => ENNReal.ofReal (-t)) := measurable_id.neg.ennreal_ofReal
    rw [lintegral_const_mul _ hMeas,hh,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
  obtain ⟨μ,_,hμ,hComp⟩ := LoeffenRenaud2010.Bridges.actual_universe_nonnegative_compensation X 1
  let j := fun t w => X.X t w-Function.leftLim (fun u => X.X u w) t
  let NX := fun w => ((Measure.count : Measure ℝ≥0).restrict {t | 0<t ∧ j t w ≠ 0}).map (fun t => (t,j t w))
  let J := fun w => ∫⁻ p in Iic (1 : ℝ≥0) ×ˢ (univ : Set ℝ), f (p.1,w)*g p.2 ∂NX w
  let loss := fun w => ENNReal.ofReal (-LoeffenRenaud2010.discountedTerminal X q x S K D w)
  have hJL : J ≤ᵐ[P] loss := Eventually.of_forall (fun w =>
    LoeffenRenaud2010.Bridges.actual_exposure_pathwise_loss_bound X x q S K M hq hK hM D hD w)
  letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable
  have hE' : MeasurableSet E := hE
  have hfM : Measurable f := measurable_const.indicator hE'
  have hfi : 0 < ∫⁻ p, f p ∂μ := by
    rw [show (∫⁻ p, f p ∂μ)=μ E by simpa [f] using (lintegral_indicator_const hE' (1 : ℝ≥0∞) (μ := μ))]
    rw [hμ E hE']
    exact hEpos
  have hg' : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => f p.1*g p.2) :=
    (hfM.comp measurable_fst).mul (hgMeas.comp measurable_snd)
  exact LoeffenRenaud2010.Bridges.infinite_marked_exposure_loss μ V P f g loss J
    hfM.aemeasurable hgMeas.aemeasurable hfi hgi (hComp _ hg') hJL
