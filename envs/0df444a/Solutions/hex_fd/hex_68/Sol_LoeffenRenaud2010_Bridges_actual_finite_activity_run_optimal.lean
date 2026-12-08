-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_finite_activity_run_optimal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:53:11.254734+00:00
-- url     : https://prove2.me/submissions/bf07a333-fa6c-491f-950d-9f4551e8df0a

import Theorems.hex_c8.hex_91.Thm_LoeffenRenaud2010_Bridges_actual_finite_mean_affine_verification_upper
import Theorems.hex_0d.hex_a5.Thm_LoeffenRenaud2010_Bridges_finite_activity_liquidation_hjb
import Theorems.hex_58.hex_05.Thm_LoeffenRenaud2010_Bridges_finite_activity_first_jump_moment
import Theorems.hex_64.hex_97.Thm_LoeffenRenaud2010_Bridges_extended_generator_agrees_on_integrable_jump_residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q) (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1) :
    LoeffenRenaud2010.finiteMean X.ν → X.σ = 0 →
    X.ν (Iio (0 : ℝ)) < ⊤ →
    X.drift < K * (∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q →
      LoeffenRenaud2010.runOptimal X q S K := by
  intro hm hσ hfin hth
  let v := fun z : ℝ => S+K*z+(1-K)*max z 0
  have vpos (z : ℝ) (hz : 0 ≤ z) : v z = S+z := by
    dsimp [v]
    rw [max_eq_left hz]
    ring
  have vneg (z : ℝ) (hz : z < 0) : v z = S+K*z := by
    simp [v,max_eq_right hz.le]
  have vC : Continuous v := by
    unfold v
    fun_prop
  have vR : ContDiffOn ℝ 1 v (Ioi 0) := by
    apply (contDiff_const.add contDiff_id).contDiffOn.congr
    intro z hz
    exact vpos z hz.le
  have hI0 := LoeffenRenaud2010.Bridges.finite_activity_first_jump_moment X.ν hm hfin
  have H (z : ℝ) (hz : 0 < z) :=
    LoeffenRenaud2010.Bridges.finite_activity_liquidation_hjb X q S K hq hK hK1 hσ hI0 hth z hz
  have vL : LoeffenRenaud2010.LocallyLipschitzDerivative v := by
    intro a b ha hab
    refine ⟨0, le_rfl, ?_⟩
    intro z hz w hw
    rw [(H z (ha.trans_le hz.1)).1,(H w (ha.trans_le hw.1)).1,sub_self,abs_zero,zero_mul]
  have hH (z : ℝ) (hz : 0 < z) : 1 ≤ deriv v z ∧
      LoeffenRenaud2010.generatorPositiveFinite X v z ∧
      LoeffenRenaud2010.generator X v z ≤ (q*v z : ℝ) := by
    obtain ⟨hd,hI,hLe⟩ := H z hz
    obtain ⟨hP,hE⟩ := LoeffenRenaud2010.Bridges.extended_generator_agrees_on_integrable_jump_residual X v z hI
    exact ⟨hd.ge,hP,by rw [hE]; exact EReal.coe_le_coe_iff.mpr hLe⟩
  have upper := LoeffenRenaud2010.Bridges.actual_finite_mean_affine_verification_upper
    X hX hcomplete q hq S K hK hK1 hm v vneg vC.continuousOn vR vL
    (by rw [vpos 0 le_rfl,add_zero]) hH
  intro x hx
  unfold LoeffenRenaud2010.valueFunction
  rw [if_neg (not_lt_of_ge hx),max_eq_left]
  refine iSup_le (fun A => iSup_le (fun hA => ?_))
  have h := upper x hx A hA
  rw [vpos x hx,add_comm S x] at h
  exact h
