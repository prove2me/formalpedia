-- Prove2me | solution 1 for Kyprianou.Ch07.finiteMeanMaximalUnitOscillationsIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:52:33.189849+00:00
-- url     : https://prove2.me/submissions/5670d6d9-1e8b-476f-bc04-1208223a5e17

import Theorems.hex_74.hex_4f.Thm_Kyprianou_Ch07_Bridges_unitResidualUniformHalf
import Theorems.hex_8c.hex_df.Thm_Kyprianou_Ch07_Bridges_countableGridLipschitzMaximalTail
import Theorems.hex_e9.hex_28.Thm_Kyprianou_Ch07_Bridges_integrableOfHalfTailBound
import Theorems.hex_3d.hex_b0.Thm_Kyprianou_Ch07_Bridges_stationaryMaximalUnitIncrementLaw
import Theorems.hex_b2.hex_d3.Thm_Kyprianou_Ch07_Bridges_unitBlockDenseCoordinateRepresentation
import Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hMoment : Integrable (fun omega => |X 1 omega|) P) :
    ∀ n : Nat, Integrable (Kyprianou.Ch07.maximalUnitIncrement X n) P := by
  let M := Kyprianou.Ch07.maximalUnitIncrement X
  obtain ⟨hm, hl⟩ := Kyprianou.Ch07.Bridges.stationaryMaximalUnitIncrementLaw P X hX
  obtain ⟨K,hK,hGood⟩ := Kyprianou.Ch07.Bridges.unitResidualUniformHalf P X hX
  let samples : Nat → NNReal
    | 0 => 0
    | 1 => 1
    | i+2 => TopologicalSpace.denseSeq NNReal i
  have hd : Dense (range samples) := by
    apply (TopologicalSpace.denseRange_denseSeq NNReal).mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i+2,rfl⟩
  have h0 : (0 : NNReal) ∈ range samples := ⟨0,rfl⟩
  have h1 : (1 : NNReal) ∈ range samples := ⟨1,rfl⟩
  have hD := Kyprianou.Ch07.Bridges.unitBlockDenseCoordinateRepresentation
    P X hX samples hd h0 h1 0
  have habs (x y : Real) : |x| ≤ |y| + |y-x| := by
    calc
      |x| = |y+(x-y)| := by congr 1; ring
      _ ≤ |y| + |x-y| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm x y]
  have htail (a : Real) (ha : K ≤ a) :
      P {w | 2*a < M 0 w} * (1/2 : ENNReal) ≤ P {w | a < |X 1 w|} := by
    have hh := Kyprianou.Ch07.Bridges.countableGridLipschitzMaximalTail
      P X hX abs measurable_id.abs habs samples a (hGood a ha)
    have hmeas : P {w | 2*a < M 0 w} ≤
        P {w | ∃ i : Nat, samples i ≤ 1 ∧ 2*a < |X (samples i) w|} := by
      apply measure_mono_ae
      filter_upwards [hD, hX.2.1] with w hw hz
      intro h
      change 2*a < M 0 w at h
      change ∃ i : Nat, samples i ≤ 1 ∧ 2*a < |X (samples i) w|
      by_contra! hn
      have hS : (⨆ i : Nat, if samples i ≤ 1 then
          ENNReal.ofReal |X (samples i) w| else 0) ≤ ENNReal.ofReal (2*a) := by
        apply iSup_le
        intro i
        split_ifs with hi
        · exact ENNReal.ofReal_le_ofReal (hn i hi)
        · exact bot_le
      have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
      rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2*a)] at ht
      simp only [Nat.cast_zero, zero_add, hz, sub_zero] at hw
      exact (not_lt_of_ge (hw.trans_le ht)) h
    apply le_trans _ hh
    gcongr
  let Y : Omega → Real := fun w => max 0 (M 0 w / 2 - K)
  have hY : AEMeasurable Y P :=
    aemeasurable_const.max (((hm 0).div aemeasurable_const).sub aemeasurable_const)
  have hy : 0 ≤ᵐ[P] Y := Eventually.of_forall fun w => le_max_left _ _
  have hz : 0 ≤ᵐ[P] (fun w => |X 1 w|) := Eventually.of_forall fun w => abs_nonneg _
  have hYint : Integrable Y P := by
    apply Kyprianou.Ch07.Bridges.integrableOfHalfTailBound P Y
      (fun w => |X 1 w|) hY hy hz hMoment
    intro t ht
    have he : {w | t < Y w} = {w | 2*(t+K) < M 0 w} := by
      ext w
      simp only [Y, mem_ofPred_eq, lt_max_iff]
      constructor
      · rintro (h|h)
        · linarith
        · linarith
      · intro h
        exact Or.inr (by linarith)
    rw [he]
    exact (htail (t+K) (by linarith)).trans (measure_mono (fun w hw => by
      change t+K < |X 1 w| at hw
      change t < |X 1 w|
      linarith))
  have hB : Integrable (fun w => 2*(Y w+K)) P :=
    (hYint.add (integrable_const K)).const_mul 2
  have hi : Integrable (M 0) P := by
    apply hB.mono' (hm 0).aestronglyMeasurable
    filter_upwards [Kyprianou.Ch07.Bridges.unitOscillationBoundsCadlag P X hX] with w hw
    have hnn : 0 ≤ M 0 w := by simpa [M] using hw 0 0 (by simp) (by simp)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have h := le_max_right 0 (M 0 w/2-K)
    dsimp [Y]
    linarith
  intro n
  exact (IdentDistrib.mk (hm n) (hm 0) (hl n)).integrable_iff.mpr hi
