-- Prove2me | solution 1 for UnitaryProducts.Prose.rounded_clock_cell_quarter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:39:55.600886+00:00
-- url     : https://prove2.me/submissions/38621eb1-bb63-4199-8de8-1f10d6f4c1a0

module
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Theorems.hex_fc.hex_a0.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_error_periodic
public import Theorems.hex_4b.hex_81.Thm_UnitaryProducts_Paper_UnitStepsProse_integral_clock_error_one
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution (k : ℝ) :
    (∫ t in k..k + 1, |t - (⌊t + 1 / 2⌋ : ℝ)|) = 1 / 4 := by
  have hperiod := clock_error_periodic.intervalIntegral_add_eq k 0
  rw [zero_add, integral_clock_error_one] at hperiod
  simpa only [clock, abs_sub_comm] using hperiod
end UnitaryProducts.Prose
