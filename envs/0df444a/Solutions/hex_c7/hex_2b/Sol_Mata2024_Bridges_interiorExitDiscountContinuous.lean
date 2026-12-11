-- Prove2me | solution 1 for Mata2024.Bridges.interiorExitDiscountContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:54:03.557981+00:00
-- url     : https://prove2.me/submissions/66eca6d5-aa2e-41d1-9afb-7f6dbd071d1b

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Theorems.hex_bb.hex_3b.Thm_Mata2024_Bridges_baseLevyInteriorPassageContinuity
import Theorems.hex_f2.hex_18.Thm_Mata2024_Bridges_shiftedFirstPassagesMeasurable
import Theorems.hex_ea.hex_bc.Thm_Mata2024_Bridges_strictCompetingDiscountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q b x : ℝ) (hq : 0<q) (hx : x∈Ioo 0 b) :
    ContinuousAt (phiUp M q b) x ∧ ContinuousAt (phiDown M q b) x := by
  let U (y : ℝ) (ω : Ω) : ℝ≥0∞ := firstAbove (fun t w => y+M.X t w) b ω
  let D (y : ℝ) (ω : Ω) : ℝ≥0∞ := firstBelow (fun t w => y+M.X t w) 0 ω
  have hmU (y : ℝ) := (Mata2024.Bridges.shiftedFirstPassagesMeasurable M b y).1
  have hmD (y : ℝ) := (Mata2024.Bridges.shiftedFirstPassagesMeasurable M b y).2
  have hc := Mata2024.Bridges.baseLevyInteriorPassageContinuity M hM b x hx
  have hT : ∀ᵐ ω ∂P,U x ω=D x ω → U x ω=⊤ := by
    filter_upwards [M.levy.cadlag_ae] with ω ho
    let Y (t : ℝ≥0) := x+M.X t ω
    have H := Noba2021.Bridges.bandExitClassification Y b (hx.1.trans hx.2)
      (by simpa only [Y,congrFun M.levy.start_zero ω,add_zero] using ⟨hx.1.le,hx.2.le⟩)
      (fun t => continuousWithinAt_const.add (ho t).1)
    intro ht
    rcases H.2.2.2 with h|⟨t,_,h⟩|⟨t,_,h⟩
    · exact h.1
    · change U x ω<D x ω at h
      exact (h.ne ht).elim
    · change D x ω<U x ω at h
      exact (h.ne ht.symm).elim
  have h : ∀ᵐ ω ∂P,ContinuousAt (fun y => U y ω) x ∧ ContinuousAt (fun y => D y ω) x ∧
      (U x ω=D x ω → U x ω=⊤) := by
    filter_upwards [hc,hT] with ω h hT
    exact ⟨h.1,h.2,hT⟩
  have h' : ∀ᵐ ω ∂P,ContinuousAt (fun y => D y ω) x ∧ ContinuousAt (fun y => U y ω) x ∧
      (D x ω=U x ω → D x ω=⊤) := h.mono (fun ω hh =>
        ⟨hh.2.1,hh.1,fun e => e.trans (hh.2.2 e.symm)⟩)
  exact ⟨Mata2024.Bridges.strictCompetingDiscountContinuous P q x hq U D hmU hmD h,
    Mata2024.Bridges.strictCompetingDiscountContinuous P q x hq D U hmD hmU h'⟩
