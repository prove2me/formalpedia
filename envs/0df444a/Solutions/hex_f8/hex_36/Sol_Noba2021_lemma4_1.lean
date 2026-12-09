-- Prove2me | solution 1 for Noba2021.lemma4_1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:26:23.972077+00:00
-- url     : https://prove2.me/submissions/6845aade-df82-4340-8795-876ebb3bbadb

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5d.hex_23.Thm_Noba2021_candidate_properties
import Theorems.hex_b5.hex_62.Thm_Noba2021_lemma4_3
import Theorems.hex_f5.hex_96.Thm_Noba2021_Bridges_discountedBarrierDenominator
import Theorems.hex_05.hex_c2.Thm_Noba2021_Bridges_barrierValueWidthDerivative
import Theorems.hex_84.hex_92.Thm_Noba2021_Bridges_positiveBarrierCashWidthContinuous
import Theorems.hex_c6.hex_27.Thm_Noba2021_Bridges_cashSlopeThresholdMaximum
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β) :
    ∀ x : ℝ, ∀ a : ℝ, Eligible M a → v M q β a x ≤ v M q β (candidate M q β) x := by
  intro x
  let c := candidate M q β
  let f (a : ℝ) := v M q β a x
  let d (a : ℝ) := nuX M q x a * (β*nu M q a-1)/(1-nu M q a*nuX M q 0 a)
  obtain ⟨_,_,hc,hcel,hbelow,habove,_,_,_⟩ :=
    Noba2021.candidate_properties P F M hM q hq hreg β hβ
  obtain ⟨hL,hR⟩ :=
    Noba2021.Bridges.positiveBarrierCashWidthContinuous P F M hM q hq x
  have hf : ContinuousOn f (Ioi 0) := hL.sub (continuousOn_const.mul hR)
  have hc0 (hBV : BV M) : ContinuousWithinAt f (Ioi 0) 0 := by
    obtain ⟨hu,hd⟩ := Noba2021.lemma4_3 P F M hM q hq x hBV
    exact hu.sub (tendsto_const_nhds.mul hd)
  have hD (a : ℝ) (ha : 0 < a) :
      Tendsto (fun ε : ℝ => (f (a+ε)-f a)/ε) (𝓝[>] 0) (𝓝 (d a)) :=
    (Noba2021.Bridges.barrierValueWidthDerivative P F M hM q hq β x a ha).2
  have hlo (a : ℝ) (ha : 0 < a) (hac : a < c) : 0 ≤ d a := by
    have H := Noba2021.Bridges.discountedBarrierDenominator M q a hq ha
    exact div_nonneg (mul_nonneg (H.2.2.1 x).1
      (sub_nonneg.mpr (hbelow a ha hac).le)) H.2.2.2.le
  have hhi (a : ℝ) (ha : c < a) : d a ≤ 0 := by
    have H := Noba2021.Bridges.discountedBarrierDenominator M q a hq (hc.trans_lt ha)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (H.2.2.1 x).1
      (sub_nonpos.mpr (habove a ha))) H.2.2.2.le
  have hm := Noba2021.Bridges.cashSlopeThresholdMaximum f d c hc hf hD hlo hhi (fun h => by
    have hBV : BV M := hcel.elim (fun h₀ => False.elim (by linarith)) (fun H => H.2)
    exact hc0 hBV)
  intro a ha
  change f a ≤ f c
  rcases ha with ha|⟨rfl,hBV⟩
  · exact hm a ha
  · rcases eq_or_lt_of_le hc with h|h
    · exact (congrArg f h).le
    · have hcl : (0:ℝ) ∈ closure (Ioo 0 c) := by
        rw [closure_Ioo h.ne]
        exact ⟨le_rfl,h.le⟩
      exact ((hc0 hBV).mono (fun t ht => ht.1)).closure_le hcl continuousWithinAt_const
        (fun t ht => hm t ht.1)
