-- Prove2me | solution 1 for GlobalTheory.FockDeg.plusPart_omAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:11:40.380116+00:00
-- url     : https://prove2.me/submissions/f104d7b2-edc3-478c-906d-ad5449163910

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Theorems.hex_45.hex_9d.Thm_GlobalTheory_FockDeg_plusPart_add
import Theorems.hex_ea.hex_15.Thm_GlobalTheory_FockDeg_omAct_eq_up_add_down
import Theorems.hex_b2.hex_83.Thm_GlobalTheory_FockDeg_upOp_mem
import Theorems.hex_9e.hex_64.Thm_GlobalTheory_FockDeg_downOp_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDeg
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial Matrix
variable {p q r s : ℕ}
namespace GlobalTheory.FockDeg
theorem _root_.solution {M : Matrix (Ln p q r s) (Ln p q r s) ℂ}
    (hM : ∀ l l', linePos l = linePos l' → M l l' = 0) (P : Pol p q r s) :
    plusPart (omAct p q r s M) P = upOp M P := by
  rw [omAct_eq_up_add_down hM]
  exact plusPart_add _ _ (upOp_mem M) (downOp_mem M) P
end GlobalTheory.FockDeg
