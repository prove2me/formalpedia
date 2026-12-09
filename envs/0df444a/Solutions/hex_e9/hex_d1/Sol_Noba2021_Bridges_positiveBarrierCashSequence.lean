-- Prove2me | solution 1 for Noba2021.Bridges.positiveBarrierCashSequence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:59:52.755591+00:00
-- url     : https://prove2.me/submissions/c55a40da-4623-4d2b-8354-63d9e95d592e

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_34.hex_48.Thm_Noba2021_lemma3_2
import Theorems.hex_8c.hex_d6.Thm_Noba2021_Bridges_nestedBarrierCashOrder
import Theorems.hex_bf.hex_95.Thm_Noba2021_Bridges_expectedCashCumulativeDominatedLimitGeneral
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0 < q) (x w c : ℝ) (hw : 0 < w) (hc : 0 < c)
    (a : ℕ → ℝ) (ha : ∀ n, c ≤ a n)
    (hconv : ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun n => (barrier M (a n) x).L t ω) atTop (𝓝 ((barrier M w x).L t ω)) ∧
      Tendsto (fun n => (barrier M (a n) x).R t ω) atTop (𝓝 ((barrier M w x).R t ω))) :
    Tendsto (fun n => VL M q x (a n)) atTop (𝓝 (VL M q x w)) ∧
      Tendsto (fun n => VR M q x (a n)) atTop (𝓝 (VR M q x w)) := by
  let π := barrier M w x
  let δ := barrier M c x
  let ρ (n : ℕ) := barrier M (a n) x
  have hp := (Noba2021.reflection_exists P F M w x (Or.inl hw)).1
  have hd := (Noba2021.reflection_exists P F M c x (Or.inl hc)).1
  have hr (n : ℕ) := (Noba2021.reflection_exists P F M (a n) x (Or.inl (hc.trans_le (ha n)))).1
  have hD := (Noba2021.lemma3_2 P F M hM q hq c x hc).2
  have hwf := (Noba2021.lemma3_2 P F M hM q hq w x hw).2
  have hdom := ae_all_iff.mpr fun n => Noba2021.Bridges.nestedBarrierCashOrder P F M c (a n) x
    (Or.inl hc) (ha n)
  have hL : Tendsto (fun n => dividendNPV P q (ρ n)) atTop (𝓝 (dividendNPV P q π)) := by
    refine Noba2021.Bridges.expectedCashCumulativeDominatedLimitGeneral P π.L δ.L (fun n => (ρ n).L)
      (fun t => (hd.1.1 t).mono (F.le t) le_rfl) (fun n t => ((hr n).1.1 t).mono (F.le t) le_rfl)
      ?_ ?_ (fun n => ?_) ?_ q hq hD.1
    · filter_upwards [hp.1.2.2] with ω ho
      exact ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩
    · filter_upwards [hd.1.2.2] with ω ho
      exact ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩
    · filter_upwards [(hr n).1.2.2] with ω ho
      exact ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩
    · filter_upwards [hconv,hdom] with ω ho hδ
      exact fun t => ⟨(ho t).1,fun n => ((hδ n).2.2 t).1⟩
  have hR : Tendsto (fun n => injectionNPV P q (ρ n)) atTop (𝓝 (injectionNPV P q π)) := by
    refine Noba2021.Bridges.expectedCashCumulativeDominatedLimitGeneral P π.R δ.R (fun n => (ρ n).R)
      (fun t => (hd.1.2.1 t).mono (F.le t) le_rfl) (fun n t => ((hr n).1.2.1 t).mono (F.le t) le_rfl)
      ?_ ?_ (fun n => ?_) ?_ q hq hD.2
    · filter_upwards [hp.1.2.2] with ω ho
      exact ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2⟩
    · filter_upwards [hd.1.2.2] with ω ho
      exact ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2⟩
    · filter_upwards [(hr n).1.2.2] with ω ho
      exact ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2⟩
    · filter_upwards [hconv,hdom] with ω ho hδ
      exact fun t => ⟨(ho t).2,fun n => ((hδ n).2.2 t).2.1⟩
  exact ⟨(ENNReal.continuousAt_toReal hwf.1.ne).tendsto.comp hL,
    (ENNReal.continuousAt_toReal hwf.2.ne).tendsto.comp hR⟩
