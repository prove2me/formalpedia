-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.F.chT_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:47:06.019207+00:00
-- url     : https://prove2.me/submissions/fb211a5c-6176-48ce-8a85-dbc5d9020a1b

import Mathlib
import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_d2.hex_25.Def_ReciprocityTheory_L2DbarEstimates_Localization_ChartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set Function
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
theorem solution {n : ℕ} {M : Type*} [MeasurableSpace M] (μ : Measure M) (G : M → V n)
    (hG : AEStronglyMeasurable G μ) (j : Fin n) : AEStronglyMeasurable (fun x => G x j) μ := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
