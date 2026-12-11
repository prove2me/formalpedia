-- Prove2me | solution 1 for Mata2024.Bridges.independentStoppedRegulatorCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:48:52.490569+00:00
-- url     : https://prove2.me/submissions/5e199f8f-0cba-4bb9-96ff-e7a5a5085f7f

import Theorems.hex_a6.hex_60.Thm_Mata2024_Bridges_stoppedRegulatorDiscountRawVersion
import Theorems.hex_a9.hex_92.Thm_Mata2024_Bridges_stoppedDiscountAverage
import Theorems.hex_64.hex_96.Thm_Mata2024_Bridges_pathMeasureSupportNonnegative
import Theorems.hex_2a.hex_b5.Thm_Mata2024_Bridges_independentSegmentTonelli
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → U) (T : Ω → ℝ≥0)
    (hX : Measurable X) (hT : Measurable T) (hI : IndepFun T X P)
    (q r : ℝ) (hq : 0 < q)
    (hTail : ∀ t : ℝ≥0, P {ω | t < T ω} = ENNReal.ofReal (Real.exp (-r*(t:ℝ))))
    (A : ℝ≥0 → Ω → ℝ) (g : ℝ≥0×U → ℝ) (hg : Measurable g)
    (hA : ∀ᵐ ω ∂P, (∀ t, A t ω = g (t,X ω)) ∧ Monotone (fun t => A t ω) ∧
        0 ≤ A 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) :
    stoppedNPV P q A T = ∫⁻ ω, discountedIntegral (q+r) (fun t => A t ω) ∂P := by
  obtain ⟨G,hmG,hG⟩ := Mata2024.Bridges.stoppedRegulatorDiscountRawVersion g hg q hq
  let R (ω : Ω) : ℝ := T ω
  have hmR : Measurable R := measurable_coe_nnreal_real.comp hT
  have hIR : IndepFun R X P := hI.comp measurable_coe_nnreal_real measurable_id
  let ν := P.map R
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmR.aemeasurable
  have hν (s : ℝ) (hs : 0 ≤ s) : ν (Ioi s) = ENNReal.ofReal (Real.exp (-r*s)) := by
    unfold ν
    rw [Measure.map_apply hmR measurableSet_Ioi]
    have he : R ⁻¹' Ioi s = {ω | s.toNNReal < T ω} := by
      ext ω
      change s < (T ω:ℝ) ↔ s.toNNReal < T ω
      simpa only [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hs]
    rw [he,hTail,Real.coe_toNNReal _ hs]
  have hPos : ∀ᵐ a ∂ν, 0 ≤ a := by
    apply ae_iff.mpr
    simp only [not_le]
    change ν (Iio (0:ℝ)) = 0
    unfold ν
    rw [Measure.map_apply hmR measurableSet_Iio]
    have he : R ⁻¹' Iio (0:ℝ) = ∅ := by
      ext ω
      simp only [mem_preimage,mem_Iio,mem_empty_iff_false,iff_false,not_lt]
      exact (T ω).coe_nonneg
    rw [he,measure_empty]
  have hi := Mata2024.Bridges.independentSegmentTonelli P R X hmR hX hIR
      (fun _ => 1) measurable_const G hmG
  simp only [one_mul] at hi
  unfold stoppedNPV
  calc
    _ = ∫⁻ ω,G (X ω,R ω) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hA] with ω h
      exact (hG (X ω) (fun t => A t ω) h.1 h.2.1 h.2.2.1 h.2.2.2 (R ω) (T ω).coe_nonneg).symm
    _ = ∫⁻ ω, (∫⁻ a,G (X ω,a) ∂ν) ∂P := hi
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hA] with ω h
      let S : ℝ≥0 → ℝ := fun t => A t ω
      obtain ⟨hS,hFin⟩ := Mata2024.Bridges.pathMeasureSupportNonnegative S h.2.1 h.2.2.1 h.2.2.2
      letI : SFinite (pathMeasure S) := hFin
      have hEq : (∫⁻ a,G (X ω,a) ∂ν) =
          ∫⁻ a,(∫⁻ s in Ico (0:ℝ) a,ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure S) ∂ν :=
        lintegral_congr_ae (hPos.mono (hG (X ω) S h.1 h.2.1 h.2.2.1 h.2.2.2))
      exact hEq.trans (Mata2024.Bridges.stoppedDiscountAverage ν (pathMeasure S) hS q r hν)
