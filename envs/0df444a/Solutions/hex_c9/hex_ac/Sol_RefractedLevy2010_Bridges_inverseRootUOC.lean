-- Prove2me | solution 1 for RefractedLevy2010.Bridges.inverseRootUOC
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:26:14.174803+00:00
-- url     : https://prove2.me/submissions/8ad5aca9-d448-4ca5-b446-57c079a7ee56

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d4.hex_a7.Thm_RefractedLevy2010_Bridges_inclusiveEntranceClock
import Theorems.hex_4a.hex_d9.Thm_RefractedLevy2010_Bridges_classicalOneSidedRootTransform
import Theorems.hex_cd.hex_1d.Thm_RefractedLevy2010_Bridges_upperExitUOCConvergence

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (Φn : ℕ → Filtration ℝ≥0 mΩ) (Xn : ∀ n, SpectrallyNegativeLevy P (Φn n))
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (hXn : ∀ n, ¬ ((Xn n).BoundedVariation ∧ (Xn n).drift ≤ 0))
    (hUOC : UniformOnCompacts P (fun n => (Xn n).X) X.X)
    (q : ℝ) (hq : 0 < q) (r : ℝ) (hr : IsRoot X.ψ q r)
    (rn : ℕ → ℝ) (hrn : ∀ n, IsRoot (Xn n).ψ q (rn n)) :
    Tendsto rn atTop (𝓝 r) := by
  letI := X.isProbability
  have hT (b : ℝ) : Measurable (upper X.X b) := by
    by_cases hb : 0 ≤ b
    · exact (Bridges.classicalOneSidedRootTransform X hX q hq.le r hr b hb).1
    · have he : upper X.X b = (fun _ : Ω => (0 : ℝ≥0∞)) := by
        funext ω
        let A := Ioi b
        have hz : X.X 0 ω ∈ A := by simpa [A,X.X_zero] using (lt_of_not_ge hb)
        rw [show upper X.X b ω = _ from
          Bridges.inclusiveEntranceClock (fun t => X.X t ω) A isOpen_Ioi (X.rightCont ω 0)]
        exact le_antisymm ((iInf_le _ (0 : ℝ≥0)).trans (iInf_le _ hz)) bot_le
      rw [he]
      exact measurable_const
  have ht (b : ℝ) (hb : 0 ≤ b) :
      exitValue P q (upper X.X b) Set.univ = Real.exp (-r*b) :=
    (Bridges.classicalOneSidedRootTransform X hX q hq.le r hr b hb).2
  have hC : ContinuousAt (fun s : ℝ => exitValue P q (upper X.X s) Set.univ) 1 := by
    have h : ContinuousAt (fun s : ℝ => Real.exp (-r*s)) 1 := by fun_prop
    apply h.congr
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with b hb
    exact (ht b hb.le).symm
  have hN (n : ℕ) :=
    Bridges.classicalOneSidedRootTransform (Xn n) (hXn n) q hq.le (rn n) (hrn n) 1 zero_le_one
  have hU := Bridges.upperExitUOCConvergence P X.X (fun n => (Xn n).X) hUOC q 1 hq
    hT (fun n => (hN n).1) hC
  simp_rw [(fun n => (hN n).2),ht 1 zero_le_one,mul_one] at hU
  have hlog := (Real.continuousAt_log (Real.exp_pos (-r)).ne').tendsto.comp hU
  simpa only [Function.comp_def,Real.log_exp,neg_neg] using hlog.neg
