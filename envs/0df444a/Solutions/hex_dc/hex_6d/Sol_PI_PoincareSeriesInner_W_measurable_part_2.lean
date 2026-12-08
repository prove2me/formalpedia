-- Prove2me | solution 2 for PI.PoincareSeriesInner.W.measurable_part
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:45.563186+00:00
-- url     : https://prove2.me/submissions/05bd7d3f-f8bf-440d-b472-7cd9c5774acb

import Mathlib
import Definitions.hex_31.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ComplexDoubleCosets_CplxDC
import Definitions.hex_3b.hex_a0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FoldDCUnfold
import Definitions.hex_fa.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ComplexDoubleCosets_ComplexDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable
open PI PI.PoincareSeriesInner PI.PoincareSeriesInner.W
universe u
theorem solution (k : Fin 4) : Measurable (part k) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold part; first | fun_prop | continuity | measurability | simp_all | aesop)
