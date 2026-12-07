-- Prove2me | solution 2 for GlobalTheory.UnipChange.continuous_linear
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:49:27.312263+00:00
-- url     : https://prove2.me/submissions/0d30795d-bd85-4e24-b200-9d4bb247cea6

import Mathlib
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitriangularMapInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Pointwise
open GlobalTheory GlobalTheory.UnipChange
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointRadical
variable {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalDivisionRing k]
  {r : ℕ} {b : Fin r → ℕ}
theorem solution {ι : Type} [Fintype ι] (L : (ι → k) →ₗ[k] ι → k) : Continuous L := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
