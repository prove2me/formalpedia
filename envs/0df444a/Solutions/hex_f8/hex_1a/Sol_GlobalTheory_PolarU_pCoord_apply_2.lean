-- Prove2me | solution 2 for GlobalTheory.PolarU.pCoord_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:38:51.272914+00:00
-- url     : https://prove2.me/submissions/5d61119e-2aaa-4206-ba87-68990e6c4397

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_7d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetComplexification
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetSinhcAdjointUpperRightCoordEqPolJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PolarU
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
theorem solution {p q : ℕ} (C : Fin p → Fin q → ℂ) (ab : PIx p q) :
    pCoord p q C ab = pY C ab.1.1 ab.1.2 := by 
  rfl
