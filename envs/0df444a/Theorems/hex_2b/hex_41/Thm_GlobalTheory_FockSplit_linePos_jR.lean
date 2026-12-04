-- Prove2me | Theorems.hex_2b.hex_41.Thm_GlobalTheory_FockSplit_linePos_jR
-- name    : GlobalTheory.FockSplit.linePos_jR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:59:59.770543+00:00
-- url     : https://prove2.me/theorems/2b4142e3-ba87-5d66-a19c-505f9b8fab3e
-- title:
--   Fock Split: line Pos j R
-- statement:
--   The Fock Split construction uses the line Pos j R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroEquivariantPairingHasForm.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroEquivariantPairingHasForm.lean#L32-L33

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_0c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open scoped TensorProduct
open GlobalTheory GlobalTheory.FockSplit
variable {P Q R S : ℕ}

theorem GlobalTheory.FockSplit.linePos_jR (l : Ln P Q R 0) : linePos (jR P Q R S l) = linePos l := by sorry
