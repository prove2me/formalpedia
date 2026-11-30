-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.integrableTransformedUnitMaxima
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:00:24.456234+00:00
-- url     : https://prove2.me/submissions/d1181037-6a0e-46e8-9b0d-46ced1a5a89d

import Theorems.hex_4d.hex_43.Thm_AvramDividend_Classical_avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
import Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
import Theorems.hex_7a.hex_f0.Thm_Kyprianou_Ch07_Bridges_stationaryWholeShiftedPathLaw
import Theorems.hex_74.hex_4f.Thm_Kyprianou_Ch07_Bridges_unitResidualUniformHalf
import Theorems.hex_8c.hex_df.Thm_Kyprianou_Ch07_Bridges_countableGridLipschitzMaximalTail
import Theorems.hex_e9.hex_28.Thm_Kyprianou_Ch07_Bridges_integrableOfHalfTailBound
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (g : Real → Real) (hg : Continuous g) (hg0 : g 0 = 0)
    (hgn : ∀ x, 0 ≤ g x) (hLip : ∀ x y : Real, g x ≤ g y + |y-x|)
    (hMoment : Integrable (fun w => g (X 1 w)) P) :
    ∃ M : Nat → Omega → Real,
      (∀ n, AEMeasurable (M n) P) ∧
      (∀ n, P.map (M n) = P.map (M 0)) ∧ Integrable (M 0) P ∧
      (∀ᵐ w ∂P, ∀ (n : Nat) (t : NNReal), (n : NNReal) ≤ t →
        t ≤ (n+1 : NNReal) → g (X t w - X n w) ≤ M n w) := by
  classical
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
  let G : (NNReal → Real) → Real := fun f =>
    (⨆ i : Nat, if samples i ≤ 1 then ENNReal.ofReal (g (f (samples i))) else 0).toReal
  have hG : Measurable G := by
    unfold G
    apply Measurable.ennreal_toReal
    apply Measurable.iSup
    intro i
    by_cases h : samples i ≤ 1
    · simp only [if_pos h]
      exact (hg.measurable.comp (measurable_pi_apply (samples i))).ennreal_ofReal
    · simp only [if_neg h]
      exact measurable_const
  let V (n : Nat) (w : Omega) (t : NNReal) := X ((n : NNReal)+t) w-X n w
  let M (n : Nat) := G ∘ V n
  have hV (n : Nat) : Measurable (V n) :=
    measurable_pi_lambda _ (fun t => (hX.1 ((n : NNReal)+t)).sub (hX.1 n))
  have hm (n : Nat) : Measurable (M n) := hG.comp (hV n)
  have hl (n : Nat) : P.map (M n) = (P.map (fun w t => X t w)).map G := by
    rw [show M n = G ∘ V n from rfl, ← Measure.map_map hG (hV n)]
    exact congrArg (fun mu => mu.map G)
      (Kyprianou.Ch07.Bridges.stationaryWholeShiftedPathLaw P X hX (n : NNReal))
  refine ⟨M, fun n => (hm n).aemeasurable, fun n => (hl n).trans (hl 0).symm, ?_, ?_⟩
  · obtain ⟨K,hK,hGood⟩ := Kyprianou.Ch07.Bridges.unitResidualUniformHalf P X hX
    have htail (a : Real) (ha : K ≤ a) :
        P {w | 2*a < M 0 w} * (1/2 : ENNReal) ≤ P {w | a < g (X 1 w)} := by
      have hh := Kyprianou.Ch07.Bridges.countableGridLipschitzMaximalTail
        P X hX g hg.measurable hLip samples a (hGood a ha)
      have hmeas : P {w | 2*a < M 0 w} ≤
          P {w | ∃ i : Nat, samples i ≤ 1 ∧ 2*a < g (X (samples i) w)} := by
        apply measure_mono_ae
        filter_upwards [hX.2.1] with w hz
        intro h
        change 2*a < M 0 w at h
        change ∃ i : Nat, samples i ≤ 1 ∧ 2*a < g (X (samples i) w)
        by_contra! hn
        have hS : (⨆ i : Nat, if samples i ≤ 1 then
            ENNReal.ofReal (g (X (samples i) w)) else 0) ≤ ENNReal.ofReal (2*a) := by
          apply iSup_le
          intro i
          split_ifs with hi
          · exact ENNReal.ofReal_le_ofReal (hn i hi)
          · exact bot_le
        have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
        rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2*a)] at ht
        exact (not_lt_of_ge (by simpa [M,G,V,hz] using ht)) h
      apply le_trans _ hh
      gcongr
    let Y : Omega → Real := fun w => max 0 (M 0 w / 2 - K)
    have hY : AEMeasurable Y P :=
      aemeasurable_const.max (((hm 0).aemeasurable.div aemeasurable_const).sub aemeasurable_const)
    have hy : 0 ≤ᵐ[P] Y := Eventually.of_forall fun w => le_max_left _ _
    have hz : 0 ≤ᵐ[P] (fun w => g (X 1 w)) := Eventually.of_forall fun w => hgn _
    have hYint : Integrable Y P := by
      apply Kyprianou.Ch07.Bridges.integrableOfHalfTailBound P Y
        (fun w => g (X 1 w)) hY hy hz hMoment
      intro t ht
      have he : {w | t < Y w} = {w | 2*(t+K) < M 0 w} := by
        ext w
        simp only [Y, mem_ofPred_eq, lt_max_iff]
        constructor
        · rintro (h|h) <;> linarith
        · intro h
          exact Or.inr (by linarith)
      rw [he]
      exact (htail (t+K) (by linarith)).trans (measure_mono (fun w hw => by
        change t+K < g (X 1 w) at hw
        change t < g (X 1 w)
        linarith))
    have hB : Integrable (fun w => 2*(Y w+K)) P :=
      (hYint.add (integrable_const K)).const_mul 2
    apply hB.mono' (hm 0).aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      have hnn : 0 ≤ M 0 w := ENNReal.toReal_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have h := le_max_right 0 (M 0 w/2-K)
      dsimp [Y]
      linarith
  · filter_upwards [hX.2.2.2.2,
      Kyprianou.Ch07.Bridges.unitOscillationBoundsCadlag P X hX] with w hw hb
    intro n t hnt htt
    let f : NNReal → Real := fun s => g (X ((n : NNReal)+s) w-X n w)
    have hr (u : NNReal) : ContinuousWithinAt f (Ici u) u := by
      have h := (hw ((n : NNReal)+u)).1.comp
        (continuousAt_const.add continuousAt_id).continuousWithinAt
        (show MapsTo (fun t : NNReal => (n : NNReal)+t)
          (Ici u) (Ici ((n : NNReal)+u)) from fun t ht => by
            change u ≤ t at ht
            change (n : NNReal)+u ≤ (n : NNReal)+t
            exact add_le_add_right ht _)
      exact hg.continuousAt.comp_continuousWithinAt (h.sub continuousWithinAt_const)
    have hz : f 0 = 0 := by simp [f,hg0]
    have hb' : BddAbove (range (fun s : Icc (0 : NNReal) 1 => f s.1)) := by
      refine ⟨Kyprianou.Ch07.maximalUnitIncrement X n w, ?_⟩
      rintro _ ⟨s,rfl⟩
      have h := hLip (X ((n : NNReal)+s.1) w-X n w) 0
      rw [hg0,zero_add,zero_sub,abs_neg] at h
      exact h.trans (hb n _ (by simp) (add_le_add_right s.2.2 _))
    have he := AvramDividend.Classical.avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
      f hr hz samples hd h0 1 h1 hb'
    have hE : M n w = ⨆ s : Icc (0 : NNReal) 1, f s.1 := he
    rw [hE]
    let s : Icc (0 : NNReal) 1 := ⟨t-(n : NNReal),bot_le,
      tsub_le_iff_right.mpr (by simpa [add_comm] using htt)⟩
    have hs : f s.1 ≤ ⨆ u : Icc (0 : NNReal) 1, f u.1 := le_ciSup hb' s
    simpa [f,s,add_tsub_cancel_of_le hnt] using hs
