-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.centeredScaleConvolutionGenerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T21:05:28.100348+00:00
-- url     : https://prove2.me/submissions/f5e7ca33-2b04-4b30-bc64-c21c77660855

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_7b.hex_ef.Thm_Noba2018_Periodic_Bridges_shiftedCausalGenerator
import Theorems.hex_9b.hex_d9.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionPositiveGenerator
import Theorems.hex_6a.hex_fc.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionOriginJets
import Theorems.hex_85.hex_33.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionRegularity
import Theorems.hex_e4.hex_74.Thm_Noba2018_Periodic_Bridges_centeredConvolutionAsCausalPrimitive
import Theorems.hex_5c.hex_74.Thm_Noba2018_Periodic_wbarNonpositive
import Theorems.hex_20.hex_b1.Thm_AvramDividend_Classical_scaleFunction_zero_origin_gaussian_without_standing
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : RiskModel L) (d : ℝ) (hd : 0 < d) (W V : ℝ → ℝ)
    (hV : IsScaleFunction L d V) (hV1 : ContDiffOn ℝ 1 V (Ioi 0))
    (hW : ContDiffOn ℝ 2 W (Ioi 0)) (hWm : MonotoneOn W (Ici 0))
    (b x : ℝ) (hb : 0 < b) :
    let H (z : ℝ) := Noba2018.Periodic.convolution W V b z-W b*Wbar V (z-b)
    L.GeneratorIntegrable H x ∧
    discountedGenerator L d H x = (if x ≤ b then 0 else W x-W b) ∧
    Differentiable ℝ H ∧ (0 < L.σ → Differentiable ℝ (deriv H)) := by
  dsimp only
  let ρ (u : ℝ) := deriv W (b+u)
  let ρ' (u : ℝ) := deriv (deriv W) (b+u)
  let C (s : ℝ) := ∫ u in Ioo (0:ℝ) s, ρ u*Wbar V (s-u)
  let H (z : ℝ) := Noba2018.Periodic.convolution W V b z-W b*Wbar V (z-b)
  have hW1 : ContDiffOn ℝ 1 W (Ioi 0) := hW.of_le (by norm_num)
  have hW' : ContDiffOn ℝ 1 (deriv W) (Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).1 hW).2.2
  have hρM : Measurable ρ := (measurable_deriv W).comp (measurable_const.add measurable_id)
  have hρn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ ρ t := by
    have H := hWm.derivWithin_nonneg (x := b+t)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds (hb.trans_le (le_add_of_nonneg_right ht)))] at H
    exact H
  have hρ (t : ℝ) (ht : 0 ≤ t) : HasDerivAt ρ (ρ' t) t := by
    have hp : 0 < b+t := hb.trans_le (le_add_of_nonneg_right ht)
    have h := ((hW'.differentiableOn_one _ hp).differentiableAt (Ioi_mem_nhds hp)).hasDerivAt
    simpa only [ρ,ρ',Function.comp_def,id_eq,mul_one] using h.comp t ((hasDerivAt_id t).const_add b)
  have hρ' : ContinuousOn ρ' (Ici 0) :=
    (hW'.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp
      (continuous_const.add continuous_id).continuousOn
      (fun t ht => hb.trans_le (le_add_of_nonneg_right ht))
  have hρc : ContinuousOn ρ (Ici 0) := fun t ht => (hρ t ht).continuousAt.continuousWithinAt
  obtain ⟨_,hC0,hC1,hC2⟩ := Noba2018.Periodic.Bridges.causalScaleConvolutionRegularity
    V ρ ρ' hV.1 hV.2.1 hV.2.2.2.1 hV.2.2.1 hρ hρ'
  obtain ⟨h0,h2⟩ := Noba2018.Periodic.Bridges.causalScaleConvolutionOriginJets V ρ
    hV.1 hV.2.1 hV.2.2.2.1 hV.2.2.1 hρc hρn C (fun _ => rfl) hC1
  have hJet : L.σ = 0 ∨ iteratedDeriv 2 C 0 = 0 := by
    by_cases h : L.σ = 0
    · exact Or.inl h
    · have hJ := h2 (scaleFunction_zero_origin_gaussian_without_standing L d hd V hV
        (lt_of_le_of_ne L.σ_nonneg (Ne.symm h)))
      apply Or.inr
      rw [show iteratedDeriv 2 C = deriv (deriv C) by
        simpa only [iteratedDeriv_one] using (iteratedDeriv_succ (n := 1) (f := C))]
      exact hJ.deriv
  have hpos (t : ℝ) (ht : 0 < t) :=
    Noba2018.Periodic.Bridges.causalScaleConvolutionPositiveGenerator L hL d hd V hV hV1
      ρ ρ' hρM hρn hρ hρ' t ht
  have hF (t : ℝ) (ht : 0 < t) : (∫ u in Ioo (0:ℝ) t, ρ u) = W (b+t)-W b := by
    have hD (u : ℝ) (hu : u ∈ Ioo (0:ℝ) t) :
        HasDerivAt (fun z : ℝ => W (b+z)) (ρ u) u := by
      have hp : 0 < b+u := add_pos hb hu.1
      have HH := ((hW1.differentiableOn_one _ hp).differentiableAt (Ioi_mem_nhds hp)).hasDerivAt
      simpa only [ρ,Function.comp_def,id_eq,mul_one] using HH.comp u ((hasDerivAt_id u).const_add b)
    have hc : ContinuousOn (fun u : ℝ => W (b+u)) (Icc 0 t) :=
      hW.continuousOn.comp (continuous_const.add continuous_id).continuousOn
        (fun u hu => hb.trans_le (le_add_of_nonneg_right hu.1))
    have hi : IntervalIntegrable ρ volume 0 t :=
      (hρc.mono (show Icc 0 t ⊆ Ici 0 from fun _ hu => hu.1)).intervalIntegrable_of_Icc ht.le
    have J := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hc hD hi
    rwa [intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo,add_zero] at J
  have hH : H = fun z => C (z-b) := by
    funext z
    by_cases hz : z ≤ b
    · have h := sub_nonpos.mpr hz
      simp only [H,Noba2018.Periodic.convolution,if_pos hz,
        Noba2018.Periodic.wbarNonpositive V hV.1 (z-b) h,mul_zero,sub_zero]
      exact (hC0 (z-b) h).symm
    · have J := Noba2018.Periodic.Bridges.centeredConvolutionAsCausalPrimitive W V b hb hW1
        hV.2.2.1 (z-b) (sub_pos.mpr (lt_of_not_ge hz))
      rw [show b+(z-b)=z by ring] at J
      simpa only [H,C,ρ] using J
  have hCdiffNeg (t : ℝ) (ht : t < 0) : HasDerivAt C 0 t := by
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with z hz
    exact hC0 z (show z < 0 from hz).le
  have hCdiff : Differentiable ℝ C := by
    intro t
    rcases lt_trichotomy t 0 with ht|rfl|ht
    · exact (hCdiffNeg t ht).differentiableAt
    · exact h0.differentiableAt
    · exact (hC1 t ht).differentiableAt
  have hCDdiff (hσ : 0 < L.σ) : Differentiable ℝ (deriv C) := by
    intro t
    rcases lt_trichotomy t 0 with ht|rfl|ht
    · apply (hasDerivAt_const t (0:ℝ)).differentiableAt.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds ht] with z hz
      exact (hCdiffNeg z hz).deriv
    · exact (h2 (scaleFunction_zero_origin_gaussian_without_standing L d hd V hV hσ)).differentiableAt
    · exact ((hC2.contDiffAt (Ioi_mem_nhds ht)).derivWithin (m := 1) (by decide)).differentiableAt (by norm_num)
  change L.GeneratorIntegrable H x ∧ discountedGenerator L d H x = _ ∧
    Differentiable ℝ H ∧ (0 < L.σ → Differentiable ℝ (deriv H))
  rw [hH]
  obtain ⟨hi,hg⟩ := Noba2018.Periodic.Bridges.shiftedCausalGenerator L d b C
    (fun s => W (b+s)-W b) hC0 h0.deriv hJet
    (fun s hs => ⟨(hpos s hs).1,(hpos s hs).2.trans (hF s hs)⟩) x
  refine ⟨hi,by simpa only [show b+(x-b)=x by ring] using hg,
    hCdiff.comp (differentiable_id.sub_const b),?_⟩
  intro hσ
  have h : deriv (fun z => C (z-b)) = fun z => deriv C (z-b) := by
    funext z
    rw [deriv_comp_sub_const]
  rw [h]
  exact (hCDdiff hσ).comp (differentiable_id.sub_const b)
