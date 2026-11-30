-- Prove2me | solution 1 for GlobalTheory.PolarU.jac_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:24:37.911708+00:00
-- url     : https://prove2.me/submissions/e4496d08-18c4-478c-9da1-27fa29a228e7

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_f2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasFDerivAtOfCompImmersion
import Definitions.hex_04.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetUnitaryMulMul
import Definitions.hex_53.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobianActionUpperRightBlockExpCoords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open GlobalTheory GlobalTheory.PolarU
namespace GlobalTheory.PolarU
theorem _root_.solution {p q : ℕ} (B : Fin p → Fin q → ℂ) (X Z : Mat p q)
    (h : NormedSpace.exp (pY B) * X * NormedSpace.exp (pY B)
      = NormedSpace.exp (pY B) * Z * NormedSpace.exp (pY B)) : X = Z := by
  have hu := Matrix.isUnit_exp (pY B)
  exact hu.mul_left_cancel (hu.mul_right_cancel h)
end GlobalTheory.PolarU
