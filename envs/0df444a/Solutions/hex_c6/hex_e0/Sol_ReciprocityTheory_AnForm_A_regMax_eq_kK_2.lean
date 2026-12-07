-- Prove2me | solution 2 for ReciprocityTheory.AnForm.A.regMax_eq_kK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:40:07.427413+00:00
-- url     : https://prove2.me/submissions/6acf9c6a-d4ec-4894-a8e9-d245bae0aeeb

import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_2a.hex_f9.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContinuousTmaxShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open MeasureTheory Metric Filter Topology
open scoped ContDiff Interval
noncomputable section
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem solution (η : ℝ) (t : ι → ℝ) :
    regMax η t = ∫ h, tmax (fun j => t j + η * h j) * kK h := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
