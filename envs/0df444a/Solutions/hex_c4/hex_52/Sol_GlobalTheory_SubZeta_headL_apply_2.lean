-- Prove2me | solution 2 for GlobalTheory.SubZeta.headL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:25:56.619557+00:00
-- url     : https://prove2.me/submissions/1ee7b0a3-d7fa-48a5-9e26-ad85ed1f0c82

import Mathlib
import Definitions.hex_8d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.SubZeta
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
theorem solution (r : ℕ) (x : Fin (r+1) → O) : headL r x = x 0 := by 
  rfl
