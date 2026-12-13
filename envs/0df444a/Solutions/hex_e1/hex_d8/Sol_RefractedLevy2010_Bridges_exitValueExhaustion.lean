-- Prove2me | solution 1 for RefractedLevy2010.Bridges.exitValueExhaustion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:26:38.971617+00:00
-- url     : https://prove2.me/submissions/691effd7-26f0-4a89-847a-f5de9192278f

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (q : ℝ) (hq : 0 ≤ q) (T : Ω → ℝ≥0∞) (hT : Measurable T)
    (Kn : ℕ → Ω → ℝ≥0∞) (hKn : ∀ n, Measurable (Kn n)) (hMon : Monotone Kn)
    (hTop : ∀ ω, (⨆ n, Kn n ω) = ⊤) :
    Tendsto (fun n => exitValue P q T {ω | T ω < Kn n ω}) atTop
      (𝓝 (exitValue P q T Set.univ)) := by
  unfold exitValue
  simp only [mem_univ,true_and]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun n => (((measurable_const.mul hT.ennreal_toReal).exp).ite
      ((measurableSet_lt hT (hKn n)).inter (measurableSet_lt hT measurable_const))
      measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun ω => by
      split
      · rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ENNReal.toReal_nonneg)
      · simp
  · exact integrable_const 1
  · exact Eventually.of_forall fun ω => by
      by_cases h : T ω < ⊤
      · have h' : T ω < ⨆ n, Kn n ω := (hTop ω).symm ▸ h
        obtain ⟨i,hi⟩ := lt_iSup_iff.mp h'
        have hConst : Tendsto (fun _ : ℕ => Real.exp (-q*(T ω).toReal)) atTop
            (𝓝 (if T ω < ⊤ then Real.exp (-q*(T ω).toReal) else 0)) := by
          simpa only [if_pos h] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.exp (-q*(T ω).toReal))
              atTop (𝓝 (Real.exp (-q*(T ω).toReal))))
        refine hConst.congr' ?_
        filter_upwards [eventually_ge_atTop i] with n hn
        have HH := hi.trans_le (hMon hn ω)
        simp [HH,h]
      · apply tendsto_const_nhds.congr
        intro n
        simp [h]
