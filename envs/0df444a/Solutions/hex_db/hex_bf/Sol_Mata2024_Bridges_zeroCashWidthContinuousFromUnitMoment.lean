-- Prove2me | solution 1 for Mata2024.Bridges.zeroCashWidthContinuousFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:41:36.44204+00:00
-- url     : https://prove2.me/submissions/be686e30-4716-4c11-b7da-263dc7d5c96d

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_bd.hex_02.Thm_Mata2024_Bridges_zeroBarrierCashFromUnitMoment
import Theorems.hex_8f.hex_29.Thm_Noba2021_Bridges_zeroBandCumulativeSequence
import Theorems.hex_47.hex_72.Thm_Noba2021_Bridges_expectedCashCumulativeDominatedLimit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) (q : ℝ) (hq : 0 < q) (x : ℝ) (hBV : BV M) :
    Tendsto (VL M q x) (𝓝[>]0) (𝓝 (VL M q x 0)) ∧
      Tendsto (VR M q x) (𝓝[>]0) (𝓝 (VR M q x 0)) := by
  let π := barrier M 0 x
  have hp := (Noba2021.reflection_exists P F M 0 x (Or.inr ⟨rfl,hBV⟩)).1
  have hf := (Mata2024.Bridges.zeroBarrierCashFromUnitMoment P F M hM q hq x hBV).2
  have H (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝[>] (0:ℝ))) :
      Tendsto (fun n => VL M q x (b n)) atTop (𝓝 (VL M q x 0)) ∧
      Tendsto (fun n => VR M q x (b n)) atTop (𝓝 (VR M q x 0)) := by
    let a (n : ℕ) := if 0 < b n then b n else 1
    have ha (n : ℕ) : 0 < a n := by by_cases h : 0 < b n <;> simp [a,h]
    have hb' : ∀ᶠ n in atTop, 0 < b n := hb.eventually self_mem_nhdsWithin
    have hab : a =ᶠ[atTop] b := hb'.mono (fun n hn => if_pos hn)
    have ht : Tendsto a atTop (𝓝 0) := (hb.mono_right nhdsWithin_le_nhds).congr' hab.symm
    let ρ (n : ℕ) := barrier M (a n) x
    have hr (n : ℕ) := (Noba2021.reflection_exists P F M (a n) x (Or.inl (ha n))).1
    have hC := Noba2021.Bridges.zeroBandCumulativeSequence P F M x hBV a ha ht
    have hL : Tendsto (fun n => dividendNPV P q (ρ n)) atTop (𝓝 (dividendNPV P q π)) := by
      refine Noba2021.Bridges.expectedCashCumulativeDominatedLimit P π.L (fun n => (ρ n).L)
        (fun t => (hp.1.1 t).mono (F.le t) le_rfl)
        (fun n t => ((hr n).1.1 t).mono (F.le t) le_rfl) ?_ (fun n => ?_) ?_ q hq hf.1
      · filter_upwards [hp.1.2.2] with ω ho
        exact ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩
      · filter_upwards [(hr n).1.2.2] with ω ho
        exact ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩
      · filter_upwards [hC] with ω ho
        exact fun t => ⟨(ho t).1,fun n => ((ho t).2.2 n).1⟩
    have hR : Tendsto (fun n => injectionNPV P q (ρ n)) atTop (𝓝 (injectionNPV P q π)) := by
      refine Noba2021.Bridges.expectedCashCumulativeDominatedLimit P π.R (fun n => (ρ n).R)
        (fun t => (hp.1.2.1 t).mono (F.le t) le_rfl)
        (fun n t => ((hr n).1.2.1 t).mono (F.le t) le_rfl) ?_ (fun n => ?_) ?_ q hq hf.2
      · filter_upwards [hp.1.2.2] with ω ho
        exact ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2⟩
      · filter_upwards [(hr n).1.2.2] with ω ho
        exact ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2⟩
      · filter_upwards [hC] with ω ho
        exact fun t => ⟨(ho t).2.1,fun n => ((ho t).2.2 n).2⟩
    have hL' : Tendsto (fun n => VL M q x (a n)) atTop (𝓝 (VL M q x 0)) :=
      (ENNReal.continuousAt_toReal hf.1.ne).tendsto.comp hL
    have hR' : Tendsto (fun n => VR M q x (a n)) atTop (𝓝 (VR M q x 0)) :=
      (ENNReal.continuousAt_toReal hf.2.ne).tendsto.comp hR
    exact ⟨hL'.congr' (hab.mono fun _ h => congrArg (VL M q x) h),
      hR'.congr' (hab.mono fun _ h => congrArg (VR M q x) h)⟩
  exact ⟨tendsto_iff_seq_tendsto.mpr (fun _ hb => (H _ hb).1),
    tendsto_iff_seq_tendsto.mpr (fun _ hb => (H _ hb).2)⟩
