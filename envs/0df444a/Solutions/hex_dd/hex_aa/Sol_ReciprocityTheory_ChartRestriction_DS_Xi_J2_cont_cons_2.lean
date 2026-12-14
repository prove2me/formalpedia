-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Xi.J2.cont_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:46:22.287575+00:00
-- url     : https://prove2.me/submissions/4bf9f334-784b-4fc0-ac9b-4d64ef0ccd66

import Mathlib
import Definitions.hex_13.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_TailInt
import Definitions.hex_d4.hex_cc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_GaugeSplittingAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
open ReciprocityTheory.ChartRestriction.DS.Xi.J2
theorem solution {p : ℕ} : Continuous fun q : ℂ × (Fin p → ℂ) => (Fin.cons q.1 q.2 : Fin (p + 1) → ℂ) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
