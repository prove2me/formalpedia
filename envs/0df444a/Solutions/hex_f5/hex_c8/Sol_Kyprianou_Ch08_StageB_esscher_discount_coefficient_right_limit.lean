-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.esscher_discount_coefficient_right_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:55:15.583296+00:00
-- url     : https://prove2.me/submissions/e644bb7c-57bf-4b15-87e4-ab49777340d0

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_ab.hex_fc.Thm_Kyprianou_Ch08_StageB_sourceCriticalEsscherSlope
import Theorems.hex_e5.hex_1b.Thm_Kyprianou_Ch08_StageB_esscher_right_root_coefficient_limit
import Theorems.hex_9f.hex_2d.Thm_Kyprianou_Ch08_StageB_largest_root_discount_right_continuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

/-- The selected Esscher coefficient is the right limit of the noncritical
    ratio, including a zero-discount root that is not the largest root. -/
theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (p c : ℝ) (hp : 0 ≤ p) :
    Tendsto (fun h : ℝ => (h+p-ψ c)/(Phi ψ (h+p)-c)) (𝓝[>] (0 : ℝ))
      (𝓝 (esscherDownCoefficient ψ c p)) ∧
    (p = ψ c → HasEsscherCoefficientLimit ψ c) := by
  have hBridge := (sourceUpperPassageTransformV1 Ω P D ψ hψ).1
  have hR (q : ℝ) (hq : 0 ≤ q) : 0 ≤ Phi ψ q ∧ ψ (Phi ψ q) = q := (hBridge q hq).1.2.1
  have hD (q : ℝ) (hq : 0 ≤ q) (b : ℝ) (hb : 0 ≤ b) : Phi ψ q < b ↔ q < ψ b :=
    (hBridge q hq).2 b hb
  by_cases hc : p = ψ c
  · have hL : HasEsscherCoefficientLimit ψ c := by
      by_cases he : c = Phi ψ p
      · rw [he]
        exact (sourceCriticalEsscherSlope Ω P D ψ hψ p hp).2.1
      · refine ⟨0,?_⟩
        rw [← hc]
        exact (esscher_right_root_coefficient_limit ψ (Phi ψ) hR hD p c hp hc.symm).1 he
    refine ⟨?_,fun _ => hL⟩
    have h := Classical.epsilon_spec hL
    rw [esscherDownCoefficient, if_pos hc]
    refine h.congr' ?_
    filter_upwards [] with y
    simp only [hc, add_sub_cancel_right]
  · refine ⟨?_,fun he => (hc he).elim⟩
    have hNum : Tendsto (fun h : ℝ => h+p-ψ c) (𝓝[>] (0 : ℝ)) (𝓝 (p-ψ c)) := by
      have hi : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_add] using (hi.add tendsto_const_nhds).sub tendsto_const_nhds
    have hDen : Tendsto (fun h : ℝ => Phi ψ (h+p)-c) (𝓝[>] (0 : ℝ)) (𝓝 (Phi ψ p-c)) :=
      (largest_root_discount_right_continuity ψ (Phi ψ) hR hD p hp).sub tendsto_const_nhds
    have he : Phi ψ p-c ≠ 0 := by
      intro hz
      apply hc
      have hz' : Phi ψ p = c := sub_eq_zero.mp hz
      exact ((hR p hp).2).symm.trans (congrArg ψ hz')
    rw [esscherDownCoefficient,if_neg hc]
    change Tendsto ((fun h : ℝ => h+p-ψ c) / fun h => Phi ψ (h+p)-c)
      (𝓝[>] (0 : ℝ)) (𝓝 ((p-ψ c)/(Phi ψ p-c)))
    exact hNum.div hDen he
