-- Prove2me | solution 1 for Mata2024.Bridges.killedOccupationMeasureFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:15:20.496391+00:00
-- url     : https://prove2.me/submissions/cd794eff-c2d4-4bd8-af76-b325b9263186

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_8d.hex_e8.Thm_Mata2024_Bridges_killedOccupationMeasureReadback
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Measurable (fun p : ℝ≥0×Ω => X p.1 p.2))
    (q : ℝ) (hq : 0<q) (T : Ω→WithTop ℝ≥0) (hT : Measurable (fun ω => (T ω:ℝ≥0∞)))
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B →
      U B=∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-q*(s:ℝ)))*
        P {ω | (s:WithTop ℝ≥0)<T ω ∧ X s ω∈B} ∂positiveTimeLebesgue) :
    IsFiniteMeasure U := by
  refine ⟨?_⟩
  have K := Mata2024.Bridges.killedOccupationMeasureReadback P X hX q T hT U hU
    (fun _ => 1) measurable_const
  rw [lintegral_const,one_mul] at K
  rw [← K]
  have hB (ω : Ω) : (∫⁻ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0)<T ω then
      ENNReal.ofReal (Real.exp (-q*t))*1 else 0) ≤
      ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (-q*t)) := by
    apply lintegral_mono
    intro t
    change (if (t.toNNReal:WithTop ℝ≥0)<T ω then ENNReal.ofReal (Real.exp (-q*t))*1 else 0)≤_
    split_ifs <;> simp
  refine (lintegral_mono hB).trans_lt ?_
  rw [lintegral_const,measure_univ,mul_one]
  have hI : IntegrableOn (fun t : ℝ => Real.exp (-q*t)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
  exact ENNReal.ofReal_lt_top
