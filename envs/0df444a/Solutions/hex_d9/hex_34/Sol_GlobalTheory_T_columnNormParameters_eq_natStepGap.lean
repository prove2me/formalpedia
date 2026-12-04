-- Prove2me | solution 1 for GlobalTheory.T.columnNormParameters_eq_natStepGap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:20:30.412907+00:00
-- url     : https://prove2.me/submissions/cd2d563b-205b-48a7-8883-823c40308298

import Mathlib
import Definitions.hex_4c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnNormParametersEqNatStepGap
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassFam
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_81.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnNormParametersEqNatStepGapStatement
import Theorems.hex_2c.hex_45.Thm_GlobalTheory_ColumnNormCompare_numRec_eq_ofRecord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (Del h0 : ℕ), D.s.Del = (Del : ℚ) → L.etaSz = (D.R.m : ℝ) * (h0 : ℝ) → GlobalTheory.ColumnNormCompare.numDatumOfParameters D L = ofRecord D L Del h0 := by
  first | exact @GlobalTheory.ColumnNormCompare.numRec_eq_ofRecord | exact GlobalTheory.ColumnNormCompare.numRec_eq_ofRecord | (intros; apply GlobalTheory.ColumnNormCompare.numRec_eq_ofRecord <;> assumption)
end _root_.GlobalTheory.T
