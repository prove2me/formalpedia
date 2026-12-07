-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.BT.OpsModel.mem_resOrder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:47:03.27498+00:00
-- url     : https://prove2.me/submissions/28cd1b55-06c6-4591-86bb-4cbf228c46cc

import Mathlib
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.OpsModel
open GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]
theorem solution (ι : H →* T) (A : Subalgebra R (T → R)) (g : H → R) :
    g ∈ resOrder ι A ↔ ∃ f ∈ A, (fun h => f (ι h)) = g := by 
  exact Iff.rfl
