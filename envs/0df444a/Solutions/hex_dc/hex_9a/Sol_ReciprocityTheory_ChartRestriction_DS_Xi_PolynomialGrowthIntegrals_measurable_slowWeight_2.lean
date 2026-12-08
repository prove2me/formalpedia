-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Xi.PolynomialGrowthIntegrals.measurable_slowWeight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:22:53.692437+00:00
-- url     : https://prove2.me/submissions/ab777daf-d753-4b0e-94d8-a4e566f53987

import Definitions.hex_13.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_TailInt
import Definitions.hex_93.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_SlowWeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
open ReciprocityTheory.ChartRestriction.DS.Xi.PolynomialGrowthIntegrals
theorem solution {n : ℕ} (t A b : Fin n → ℝ) : Measurable (slowly t A b) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold slowly; first | fun_prop | continuity | measurability | simp_all | aesop)
