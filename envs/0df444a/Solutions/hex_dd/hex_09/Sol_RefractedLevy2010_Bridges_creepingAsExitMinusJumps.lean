-- Prove2me | solution 1 for RefractedLevy2010.Bridges.creepingAsExitMinusJumps
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:53:13.933904+00:00
-- url     : https://prove2.me/submissions/30db0ec9-2695-41c6-804f-360b52f50ff4

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_25.hex_71.Thm_RefractedLevy2010_Bridges_refractedJumpDelta
import Theorems.hex_bc.hex_57.Thm_RefractedLevy2010_Bridges_finiteRuinAtBoundary
import Theorems.hex_f3.hex_d0.Thm_RefractedLevy2010_Bridges_strictLowerJumpDensity

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (hx : 0 ≤ x)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q) (d : ℝ → ℝ) (hd : HasDensity P U q (lower U 0) d) :
    exitValue P q (lower U 0) {ω | U (lower U 0 ω).toNNReal ω = 0} =
      exitValue P q (lower U 0) univ -
        (∫⁻ y, ENNReal.ofReal (d y)*X.ν (Iio 0 ∩ {z | y+z < 0})).toReal := by
  letI := X.isProbability
  let τ := lower U 0
  let Y (ω : Ω) := U (τ ω).toNNReal ω
  let C : Set Ω := {ω | Y ω = 0}
  let E : Set Ω := {ω | Y ω < 0}
  have hν : IsLevyMeasure X.ν :=
    ⟨measure_mono_null (singleton_subset_iff.mpr (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)) X.ν_Ici,
      X.ν_integrable⟩
  letI : SigmaFinite X.ν := hν.sigmaFinite
  have h0 : ∀ᵐ ω ∂P, 0 ≤ U 0 ω := by
    filter_upwards [hU.2.2] with ω hUω
    simpa [hUω 0,X.X_zero ω] using hx
  have hStop := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 0).2
  have hTm : Measurable τ := hStop.measurable.mono hStop.measurableSpace_le le_rfl
  have hY : Measurable Y := hU.2.1.1.comp (hTm.ennreal_toNNReal.prodMk measurable_id)
  have hCm : MeasurableSet C := measurableSet_eq_fun hY measurable_const
  have hEm : MeasurableSet E := measurableSet_lt hY measurable_const
  let R (A : Set Ω) (ω : Ω) := if ω ∈ A ∧ τ ω < ⊤ then Real.exp (-q*(τ ω).toReal) else 0
  have hRi (A : Set Ω) (hA : MeasurableSet A) : Integrable (R A) P := by
    refine (integrable_const (1 : ℝ)).mono'
      (((measurable_const.mul hTm.ennreal_toReal).exp).ite (hA.inter (measurableSet_lt hTm measurable_const))
        measurable_const).aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro ω
    change ‖if ω ∈ A ∧ τ ω < ⊤ then Real.exp (-q*(τ ω).toReal) else 0‖ ≤ 1
    split
    · rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ENNReal.toReal_nonneg)
    · simp
  have hSplit : exitValue P q τ univ = exitValue P q τ C + exitValue P q τ E := by
    change (∫ ω,R univ ω ∂P) = (∫ ω,R C ω ∂P)+(∫ ω,R E ω ∂P)
    rw [← integral_add (hRi C hCm) (hRi E hEm)]
    apply integral_congr_ae
    filter_upwards [h0] with ω hω
    by_cases hw : τ ω < ⊤
    · have hy : Y ω ≤ 0 := (Bridges.finiteRuinAtBoundary U ω (hU.2.1.2.1 ω) hω
        (τ ω).toNNReal (ENNReal.coe_toNNReal hw.ne).symm).1
      rcases lt_or_eq_of_le hy with H|H
      · simp [R,C,E,hw,H,H.ne]
      · simp [R,C,E,hw,H]
    · simp [R,hw]
  have hL := Bridges.strictLowerJumpDensity X U hU.1 hU.2.1 h0
    (Bridges.refractedJumpDelta X δ b x U hU) q d hd (fun _ => 1) (fun _ => 1)
    measurable_const measurable_const
  have hENN : ENNReal.ofReal (exitValue P q τ E) =
        ∫⁻ y, ENNReal.ofReal (d y)*X.ν (Iio 0 ∩ {z | y+z < 0}) := by
    change ENNReal.ofReal (∫ ω,R E ω ∂P) = _
    have hn : ∀ᵐ ω ∂P, 0 ≤ R E ω := Eventually.of_forall fun ω => by
      dsimp [R]
      split <;> positivity
    rw [ofReal_integral_eq_lintegral_ofReal (hRi E hEm) hn]
    trans ∫⁻ y, ENNReal.ofReal (d y) *
        (∫⁻ z in Iio (0:ℝ), if y+z < 0 then ENNReal.ofReal ((1:ℝ)*1) else 0 ∂X.ν)
    · convert hL using 1
      apply lintegral_congr
      intro ω
      by_cases hw : τ ω < ⊤ <;> by_cases hy : Y ω < 0 <;>
        simp [R,E,τ,Y,hw,hy]
    · apply lintegral_congr
      intro y
      have hm : MeasurableSet {z : ℝ | y+z < 0} :=
        measurableSet_lt (measurable_const.add measurable_id) measurable_const
      have hE : (fun z => if y+z < 0 then ENNReal.ofReal ((1:ℝ)*1) else 0) =
           {z : ℝ | y+z < 0}.indicator (fun _ => (1:ℝ≥0∞)) := by
        funext z
        by_cases h : y+z < 0 <;> simp [h]
      rw [hE,lintegral_indicator hm,lintegral_const,one_mul,Measure.restrict_apply_univ,
        Measure.restrict_apply hm,inter_comm]
  have hnn : 0 ≤ exitValue P q τ E := integral_nonneg (fun ω => by
    change 0 ≤ R E ω
    dsimp [R]
    split <;> positivity)
  have hEq := congrArg ENNReal.toReal hENN
  rw [ENNReal.toReal_ofReal hnn] at hEq
  change exitValue P q τ C = _
  linarith only [hSplit,hEq]
