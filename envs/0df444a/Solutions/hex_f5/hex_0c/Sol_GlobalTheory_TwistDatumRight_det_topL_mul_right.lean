-- Prove2me | solution 1 for GlobalTheory.TwistDatumRight.det_topL_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:09:54.058134+00:00
-- url     : https://prove2.me/submissions/d799f361-2c26-4382-ba11-d359f99ec5f1

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowZeroMulRightIff
import Theorems.hex_a4.hex_d7.Thm_GlobalTheory_TwistDatumRight_topL_mul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Datum
open scoped Matrix
open GlobalTheory GlobalTheory.TwistDatumRight
variable {κ : Type} [CommRing κ] {b r : ℕ}
namespace GlobalTheory.TwistDatumRight
theorem _root_.solution (y : Matrix (Fin b) (Fin r) κ) (h : GL (Fin r) κ) :
    (topL r (y * h.1)).det = ((Matrix.GeneralLinearGroup.det h : κˣ) : κ) * (topL r y).det := by
  rw [topL_mul_right, Matrix.det_mul, mul_comm, Matrix.GeneralLinearGroup.val_det_apply]
end GlobalTheory.TwistDatumRight
