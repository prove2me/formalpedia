-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_finite_mean_affine_verification_upper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T14:15:41.153857+00:00
-- url     : https://prove2.me/submissions/1fe38824-4858-4440-9796-8c2991cd79e6

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Theorems.hex_93.hex_b0.Thm_LoeffenRenaud2010_Bridges_actual_finite_mean_smooth_verification_upper
import Theorems.hex_a9.hex_05.Thm_LoeffenRenaud2010_Bridges_actual_right_box_upper_approximants
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology Interval
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q) (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (v : ℝ → ℝ)
    (hneg : ∀ t < 0, v t=S+K*t)
    (hcont : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 1 v (Ioi 0))
    (hac : LoeffenRenaud2010.LocallyLipschitzDerivative v)
    (hzero : S ≤ v 0)
    (hHJB : ∀ x > 0, 1 ≤ deriv v x ∧
      LoeffenRenaud2010.generatorPositiveFinite X v x ∧
      LoeffenRenaud2010.generator X v x ≤ (q*v x : ℝ)) :
    ∀ x ≥ (0 : ℝ), ∀ A : ℝ≥0 → Ω → ℝ, LoeffenRenaud2010.admissible X x A →
      LoeffenRenaud2010.strategyValue X q x S K A ≤ (v x : EReal) := by
  intro x hx D hD
  have H (e : ℝ) (he : 0 < e) :
      LoeffenRenaud2010.strategyValue X q x S K D ≤ (v (x+2*e) : EReal) := by
    let w := fun z => (∫ t in (z+e)..(z+2*e), v t)/e
    obtain ⟨hC,hC2,hA,hwU,hG⟩ :=
      LoeffenRenaud2010.Bridges.actual_right_box_upper_approximants
        X q S K hK hK1 hm v hneg hcont hreg hac hzero hHJB e he
    exact (LoeffenRenaud2010.Bridges.actual_finite_mean_smooth_verification_upper
      X hX hcomplete q hq S K hK hK1 hm w e he hC hC2 hA hG x hx D hD).trans
        (EReal.coe_le_coe_iff.mpr (hwU x))
  have hL : Tendsto (fun e : ℝ => x+2*e) (𝓝[>] (0:ℝ)) (𝓝[Ici 0] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hF : Continuous (fun e : ℝ => x+2*e) := by fun_prop
      simpa using (hF.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with e he
      change 0 ≤ x+2*e
      linarith [mem_Ioi.mp he]
  have hV : Tendsto (fun e : ℝ => (v (x+2*e) : EReal)) (𝓝[>] (0:ℝ)) (𝓝 (v x : EReal)) :=
    EReal.tendsto_coe.mpr ((hcont x hx).tendsto.comp hL)
  refine ge_of_tendsto hV ?_
  filter_upwards [self_mem_nhdsWithin] with e he using H e (mem_Ioi.mp he)
