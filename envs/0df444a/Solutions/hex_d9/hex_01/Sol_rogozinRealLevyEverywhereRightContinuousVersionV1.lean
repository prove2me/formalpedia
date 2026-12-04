-- Prove2me | solution 1 for rogozinRealLevyEverywhereRightContinuousVersionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:16:38.960299+00:00
-- url     : https://prove2.me/submissions/59fb9c9e-e8c1-495c-8656-5a8c02e04459

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) :
    ∃ Y : NNReal → Ω → ℝ, IsRealLevyProcess P Y ∧ (∀ w, Y 0 w = 0) ∧
      (∀ w t, ContinuousWithinAt (fun r => Y r w) (Ici t) t) ∧
      (∀ᵐ w ∂P, ∀ t, Y t w = X t w) := by
  classical
  obtain ⟨G,hG,hmG,hGood⟩ := (hX.2.1.and hX.2.2.2.2).exists_measurable_mem
  let Y (t : NNReal) (w : Ω) := if w ∈ G then X t w else 0
  have hmy (t : NNReal) : Measurable (Y t) := Measurable.ite hmG (hX.1 t) measurable_const
  have he (w : Ω) (hw : w ∈ G) (t : NNReal) : Y t w = X t w := by simp [Y,hw]
  have h0 (w : Ω) : Y 0 w = 0 := by
    by_cases hw : w ∈ G
    · rw [he w hw, (hGood w hw).1]
    · simp [Y,hw]
  have hRight (w : Ω) (t : NNReal) : ContinuousWithinAt (fun u => Y u w) (Ici t) t := by
    by_cases hw : w ∈ G
    · simpa only [he w hw] using ((hGood w hw).2 t).1
    · simpa only [Y,if_neg hw] using (continuous_const.continuousWithinAt :
        ContinuousWithinAt (fun _ : NNReal => (0 : ℝ)) (Ici t) t)
  have hGae : ∀ᵐ w ∂P, w ∈ G := ae_iff.mpr hG
  have hev : ∀ᵐ w ∂P, ∀ t, Y t w = X t w := hGae.mono he
  have hY : IsRealLevyProcess P Y := by
    refine ⟨hmy, Filter.Eventually.of_forall h0, ?_, ?_, ?_⟩
    · intro s t
      exact (Measure.map_congr (hev.mono (fun w hw => by simp only [hw]))).trans
        ((hX.2.2.1 s t).trans (Measure.map_congr (hev.mono (fun w hw => (hw t).symm))))
    · intro n times hTime A hA
      have hEvt : P {w | ∀ i, Y (times i.succ) w - Y (times i.castSucc) w ∈ A i} =
          P {w | ∀ i, X (times i.succ) w - X (times i.castSucc) w ∈ A i} := by
        apply measure_congr
        filter_upwards [hev] with w hw
        change (∀ i, Y (times i.succ) w - Y (times i.castSucc) w ∈ A i) =
          (∀ i, X (times i.succ) w - X (times i.castSucc) w ∈ A i)
        simp only [hw]
      rw [hEvt, hX.2.2.2.1 n times hTime A hA]
      apply Finset.prod_congr rfl
      intro i hi
      apply measure_congr
      filter_upwards [hev] with w hw
      change (X (times i.succ) w - X (times i.castSucc) w ∈ A i) =
        (Y (times i.succ) w - Y (times i.castSucc) w ∈ A i)
      simp only [hw]
    · filter_upwards [hev,hX.2.2.2.2] with w hw hpath
      simpa only [hw] using hpath
  exact ⟨Y,hY,h0,hRight,hev⟩
