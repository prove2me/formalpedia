-- Prove2me | Theorems.hex_02.hex_66.Thm_GlobalTheory_FockSplit_jR_ne_jS
-- name    : GlobalTheory.FockSplit.jR_ne_jS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:06:19.751044+00:00
-- url     : https://prove2.me/theorems/0266ba00-0aa1-5203-8e9f-9677d8944778
-- title:
--   Fock Split: j R ne j S
-- statement:
--   The Fock Split construction uses the j R ne j S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroEquivariantPairingHasForm.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroEquivariantPairingHasForm.lean#L38-L43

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

theorem GlobalTheory.FockSplit.jR_ne_jS (k : Ln P Q R 0) (m : Ln P Q 0 S) : jR P Q R S k ≠ jS P Q R S m := by sorry
