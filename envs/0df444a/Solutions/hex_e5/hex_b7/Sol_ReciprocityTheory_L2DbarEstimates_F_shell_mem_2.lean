-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.F.shell_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:23:46.384484+00:00
-- url     : https://prove2.me/submissions/491dab68-ef51-4b13-84a8-79df567178ed

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_73.hex_75.Def_ReciprocityTheory_L2DbarEstimates_Localization_ShellCeilEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
theorem solution (a t : ℝ) (ht : a + 1 < t) :
    a + 1 + (⌈t - a - 2⌉₊ : ℝ) < t ∧ t ≤ a + 2 + (⌈t - a - 2⌉₊ : ℝ) := by 
  have hle : t - a - 2 ≤ (⌈t - a - 2⌉₊ : ℝ) := Nat.le_ceil (t - a - 2)
  refine ⟨?_, by linarith⟩
  by_cases h0 : 0 ≤ t - a - 2
  · have hlt : (⌈t - a - 2⌉₊ : ℝ) < (t - a - 2) + 1 := Nat.ceil_lt_add_one h0
    linarith
  · push_neg at h0
    have hc : ⌈t - a - 2⌉₊ = 0 := Nat.ceil_eq_zero.mpr (le_of_lt h0)
    rw [hc]
    norm_num
    linarith
