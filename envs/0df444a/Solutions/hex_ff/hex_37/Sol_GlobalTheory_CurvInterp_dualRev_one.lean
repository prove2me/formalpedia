-- Prove2me | solution 1 for GlobalTheory.CurvInterp.dualRev_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:18:34.565477+00:00
-- url     : https://prove2.me/submissions/be809da6-2735-44d4-8ddb-0388029b7dd9

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp
variable {q : ℕ}
namespace GlobalTheory.CurvInterp
theorem _root_.solution : dualRev (1 : Matrix (Fin q) (Fin q) ℂ) = 1 := by
  rw [dualRev, dualGram, inv_one, transpose_one]
  exact submatrix_one_equiv Fin.revPerm
end GlobalTheory.CurvInterp
