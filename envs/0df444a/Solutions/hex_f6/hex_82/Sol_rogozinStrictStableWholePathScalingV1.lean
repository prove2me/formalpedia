-- Prove2me | solution 1 for rogozinStrictStableWholePathScalingV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:14:44.276342+00:00
-- url     : https://prove2.me/submissions/4dd1b225-2c46-4739-84a9-53c96b37ede1

import Theorems.hex_59.hex_e0.Thm_Kyprianou_Ch06_Bridges_realSourceWholePathLawEq
import Mathlib
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private lemma rbTimeScale {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (a : NNReal) (ha : 0 < a)
    (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess P (fun t w => X (a*t) w) := by
  refine ⟨fun t => hX.1 (a*t), ?_, ?_, ?_, ?_⟩
  · simpa only [mul_zero] using hX.2.1
  · intro s t
    simpa only [mul_add] using hX.2.2.1 (a*s) (a*t)
  · intro n times ht A hA
    exact hX.2.2.2.1 n (fun i => a * times i)
      (fun i j hij => mul_lt_mul_of_pos_left (ht hij) ha) A hA
  · filter_upwards [hX.2.2.2.2] with w hw
    intro t
    have hC : ContinuousAt (fun u : NNReal => a*u) t := (continuous_const.mul continuous_id).continuousAt
    have hGe : Tendsto (fun u : NNReal => a*u) (𝓝[Ici t] t) (𝓝[Ici (a*t)] (a*t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hC.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_le_mul_of_nonneg_left hu ha.le
    have hR : Tendsto (fun u : NNReal => X u w) (𝓝[Ici (a*t)] (a*t)) (𝓝 (X (a*t) w)) :=
      (hw (a*t)).1
    refine ⟨hR.comp hGe, ?_⟩
    by_cases h0 : t = 0
    · exact Or.inl h0
    right
    rcases (hw (a*t)).2 with hbad | ⟨l, hl⟩
    · exact (mul_ne_zero ha.ne' h0 hbad).elim
    have hLt : Tendsto (fun u : NNReal => a*u) (𝓝[Iio t] t) (𝓝[Iio (a*t)] (a*t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hC.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_lt_mul_of_pos_left hu ha
    exact ⟨l, hl.comp hLt⟩

private lemma rbSpaceScale {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (c : ℝ) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess P (fun t w => c * X t w) := by
  refine ⟨fun t => measurable_const.mul (hX.1 t), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hX.2.1] with w hw
    rw [hw,mul_zero]
  · intro s t
    simp only [← mul_sub]
    let f (w : Ω) := X (s+t) w - X s w
    let g (z : ℝ) := c*z
    have hf : Measurable f := (hX.1 (s+t)).sub (hX.1 s)
    have hg : Measurable g := measurable_const.mul measurable_id
    have he : Measure.map f P = Measure.map (X t) P := hX.2.2.1 s t
    change Measure.map (g ∘ f) P = Measure.map (g ∘ X t) P
    rw [← Measure.map_map hg hf, he, Measure.map_map hg (hX.1 t)]
  · intro n times ht A hA
    let B (i : Fin n) := (fun x : ℝ => c*x) ⁻¹' A i
    have hB (i : Fin n) : MeasurableSet (B i) :=
      (measurable_const.mul measurable_id) (hA i)
    simpa only [B,mem_preimage,mul_sub] using hX.2.2.2.1 n times ht B hB
  · filter_upwards [hX.2.2.2.2] with w hw
    intro t
    refine ⟨continuousWithinAt_const.mul (hw t).1, ?_⟩
    rcases (hw t).2 with h0 | ⟨l,hl⟩
    · exact Or.inl h0
    · exact Or.inr ⟨c*l,tendsto_const_nhds.mul hl⟩

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ) (alpha : ℝ)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ) ^ (1/alpha)) * X 1 w ∈ B})
    (a : NNReal) (ha : 0 < a) :
    P.map (fun w t => X (a*t) w) =
      P.map (fun w t => ((a:ℝ) ^ (1/alpha)) * X t w) := by
  let c := (a:ℝ) ^ (1/alpha)
  let Y : NNReal → Ω → ℝ := fun t w => X (a*t) w
  let Z : NNReal → Ω → ℝ := fun t w => c * X t w
  change P.map (fun w t => Y t w) = P.map (fun w t => Z t w)
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hY : IsRealLevyProcess P Y := rbTimeScale P X a ha hX
  have hZ : IsRealLevyProcess P Z := rbSpaceScale P X c hX
  apply Kyprianou.Ch06.Bridges.realSourceWholePathLawEq P P Y Z hY hZ
  intro t
  by_cases ht0 : t=0
  · have he : Y t =ᵐ[P] Z t := by
      filter_upwards [hX.2.1] with w hw
      simp [ht0,Y,Z,hw]
    exact Measure.map_congr he
  · have ht : 0 < t := zero_lt_iff.mpr ht0
    have ht' : 0 ≤ (t:ℝ) := t.2
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply (hY.1 _) hB, Measure.map_apply (hZ.1 _) hB]
    change P {w | X (a*t) w ∈ B} = P {w | c * X t w ∈ B}
    rw [hStable (a*t) (mul_pos ha ht) B hB]
    let C : Set ℝ := (fun z : ℝ => c*z) ⁻¹' B
    have hC : MeasurableSet C := (measurable_const.mul measurable_id) hB
    change P {w | (((a*t:NNReal):ℝ) ^ (1/alpha)) * X 1 w ∈ B} =
      P {w | X t w ∈ C}
    rw [hStable t ht C hC]
    congr 1
    ext w
    simp only [C,c,Set.mem_ofPred_eq,mem_preimage,NNReal.coe_mul,
      Real.mul_rpow ha'.le ht',mul_assoc]
