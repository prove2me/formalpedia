-- Prove2me | solution 1 for RefractedLevy2010.Bridges.profitableLowerDensityZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:53:06.918273+00:00
-- url     : https://prove2.me/submissions/43762f50-424d-47e2-9272-7e02e886587e

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_65.hex_c5.Thm_RefractedLevy2010_theorem6_down
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_07.hex_97.Thm_RefractedLevy2010_Bridges_profitableShiftSmallRoot
import Theorems.hex_9d.hex_0f.Thm_RefractedLevy2010_Bridges_zeroScaleBoundFromMean
import Theorems.hex_1d.hex_da.Thm_RefractedLevy2010_Bridges_refractedScaleDiscountTerms
import Theorems.hex_d2.hex_1a.Thm_RefractedLevy2010_Bridges_profitableDownDensityLimit
import Theorems.hex_ca.hex_0a.Thm_RefractedLevy2010_Bridges_occupationDensityDiscountLimitLocal
import Theorems.hex_97.hex_66.Thm_RefractedLevy2010_Bridges_occupationDiscountLimit
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_81.hex_47.Thm_RefractedLevy2010_Bridges_refractedKernelBandShape
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 950000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b x : ℝ) (hδ : Standing X δ) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hm : Integrable (X.X 1) P) (hprofit : δ < ∫ ω,X.X 1 ω ∂P)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) 0 V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    HasDensity P U 0 (lower U 0) (fun y => if 0 ≤ y then
      w W V δ b x 0 * (1-δ*W (b-y))/(1-δ*W b) - kernel W V δ b x y else 0) := by
  letI := X.isProbability
  let m := ∫ ω,X.X 1 ω ∂P
  let qn (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hq (n : ℕ) : 0 < qn n := by dsimp only [qn]; positivity
  have hqn (n : ℕ) : 0 ≤ qn n ∧ qn n ≤ 1 :=
    ⟨(hq n).le,(div_le_one (by positivity : 0 < (n : ℝ)+1)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
  have hAnti : Antitone qn := by
    intro i j hij
    have h : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ)+1) (add_le_add_left h 1)
  have hQ : Tendsto qn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Wn Vn pn rn hWn hVn hpn hrn hRoots using
    (fun n => RefractedLevy2010.scalePair X δ hδ (qn n) (hq n).le)
  obtain ⟨hr,hR,_,hMean,hΨ⟩ := Bridges.profitableShiftSmallRoot X δ hδ.1 hm hprofit qn rn hq hQ hrn
  obtain ⟨hWp,hw,hk,_⟩ := Bridges.refractedScaleDiscountTerms X δ b x 1 hδ hb hx zero_le_one
    qn hqn hQ W V hW hV Wn Vn hWn hVn
  have he (n : ℕ) : X.ψ (rn n)-qn n = δ*rn n := by
    have hh := (hrn n).1.2
    change X.ψ (rn n)-δ*rn n = qn n at hh
    linarith
  have hm0 : 0 < m := hδ.1.trans hprofit
  have hWb := Bridges.zeroScaleBoundFromMean X.ψ W m b hm0 hb hMean hΨ
    ⟨hW.1,hW.2.1,hW.2.2.1,hW.2.2.2.1,fun θ hθ H => by simpa only [neg_mul] using hW.2.2.2.2 θ hθ H⟩
  have hDen : 0 < δ⁻¹-W b := sub_pos.mpr (hWb.trans_lt ((inv_lt_inv₀ hm0 hδ.1).2 hprofit))
  have hDen' : 0 < 1-δ*W b := by
    have hh := mul_pos hδ.1 hDen
    rw [mul_sub,mul_inv_cancel₀ hδ.1.ne'] at hh
    exact hh
  let d (y : ℝ) := if 0 ≤ y then w W V δ b x 0/(δ⁻¹-W b)*
      (if b ≤ y then δ⁻¹ else δ⁻¹-W (b-y))-kernel W V δ b x y else 0
  let e (y : ℝ) := if 0 ≤ y then
      w W V δ b x 0*(1-δ*W (b-y))/(1-δ*W b)-kernel W V δ b x y else 0
  obtain ⟨hPt,hBd⟩ := Bridges.profitableDownDensityLimit X δ b x hδ hb qn rn (fun n => (hq n).le)
    hr hR he W V hW Wn Vn hWn hVn hWp hw hk hDen
  have hTs := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 0).2
  have hTm := hTs.measurable.mono hTs.measurableSpace_le le_rfl
  have hD := Bridges.occupationDensityDiscountLimitLocal P U hU.2.1.1 (lower U 0) hTm
    (fun _ => lower U 0) 0 qn (fun n => downDensity (Wn n) (Vn n) δ b (rn n) x) d
    (fun n => RefractedLevy2010.theorem6_down X hcomplete δ hδ b x U hU (qn n) (hq n)
      (Wn n) (Vn n) (hWn n) (hVn n) (rn n) (hrn n) hx hb) hPt
    (fun _ _ => by
      obtain ⟨C,hC,hB⟩ := hBd
      exact ⟨C,hC,hB.mono (fun n H y _ => H y)⟩)
    (fun B hB => Bridges.occupationDiscountLimit P U hU.2.1.1 (lower U 0) hTm B hB 0 qn hAnti hQ)
  have hXm : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  have hKm := (Bridges.refractedKernelBandShape X hXm 0 δ b x x le_rfl hδ.1.le hb hx le_rfl W V hW hV).1
  have hWm := (Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1).1
  have hEm : Measurable e := by
    apply Measurable.ite measurableSet_Ici _ measurable_const
    exact (((measurable_const.sub ((hWm.comp (measurable_const.sub measurable_id)).const_mul δ)).const_mul
      (w W V δ b x 0)).div_const _).sub hKm
  have hAe : d =ᵐ[volume] e := by
    have hNe : ∀ᵐ y ∂volume, y ≠ b := by
      apply ae_iff.mpr
      have hh : {y : ℝ | ¬ y ≠ b} = {b} := by ext y; simp
      rw [hh]
      exact measure_singleton _
    filter_upwards [hNe] with y hyb
    by_cases hy : 0 ≤ y
    · simp only [d,e,if_pos hy]
      by_cases hby : b ≤ y
      · have hNeg : b-y < 0 := sub_neg.mpr (lt_of_le_of_ne hby (Ne.symm hyb))
        rw [if_pos hby,hW.1 _ hNeg]
        field_simp [hδ.1.ne',hDen.ne',hDen'.ne']
        <;> ring
      · rw [if_neg hby]
        field_simp [hδ.1.ne',hDen.ne',hDen'.ne']
        <;> ring
    · simp [d,e,hy]
  refine ⟨hEm,?_ ,?_⟩
  · filter_upwards [hAe,hD.2.1] with y he hd
    change 0 ≤ e y
    rwa [← he]
  · intro B hB
    rw [hD.2.2 B hB]
    apply lintegral_congr_ae
    have h : d =ᵐ[volume.restrict B] e := ae_mono Measure.restrict_le_self hAe
    exact h.mono (fun _ H => congrArg ENNReal.ofReal H)
