-- Prove2me | solution 1 for Kac.lintegral_returnTime_of_isFiniteMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T13:31:06.689421+00:00
-- url     : https://prove2.me/submissions/974720af-2dcf-499a-a563-ab838ada0be5

module
public import Definitions.hex_af.hex_7f.Def_Kac_Defs
public import Mathlib.Data.Real.ENatENNReal
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Average
public import Definitions.hex_09.hex_35.Def_Kac_Basic
public import Theorems.hex_f8.hex_43.Thm_Kac_lintegral_returnTime_eq_tsum
public import Theorems.hex_e6.hex_53.Thm_Kac_tsum_measure_lt_returnTime_of_isFiniteMeasure

set_option autoImplicit false
@[expose] public section
public section
open Set Filter MeasureTheory Topology
open scoped ENNReal
open Kac
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α} {A : Set α}
variable [IsFiniteMeasure μ]
namespace Kac
theorem _root_.solution (hf : MeasurePreserving f μ μ)
    (hA : MeasurableSet A) :
    ∫⁻ x in A, (returnTime f A x : ℝ≥0∞) ∂μ = μ (⋃ k : ℕ, f^[k] ⁻¹' A) := by
  rw [lintegral_returnTime_eq_tsum hf.measurable hA,
    tsum_measure_lt_returnTime_of_isFiniteMeasure hf hA]
end Kac
