-- Prove2me | Theorems.hex_28.hex_ac.Thm_P2M_GlobalTheory_CharPair_Down_embR_eq__05b922c714a8
-- name    : P2M_GlobalTheory_CharPair_Down_embR_eq__05b922c714a8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:19.622623+00:00
-- url     : https://prove2.me/theorems/28acaf43-e5c3-5686-bedc-9528712a65f1
-- title:
--   P2 M Global Theory Char Pair Down emb R eq  05b922c714a8: P2 M Global Theory Char Pair Down emb R eq  05b922c714a8
-- statement:
--   The P2 M Global Theory Char Pair Down emb R eq  05b922c714a8 construction uses the P2 M Global Theory Char Pair Down emb R eq  05b922c714a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionLowerLeftCommutesEmbedding.lean#L207-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionLowerLeftCommutesEmbedding.lean#L207-L208

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_be.hex_97.Def_ReciprocityTheory_SemistableReduction_AlgebraicIndependentOfDerivations
import Definitions.hex_ce.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionLowerLeftCommutesEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
noncomputable section
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.Down
variable {P Q R : ℕ}

theorem P2M_GlobalTheory_CharPair_Down_embR_eq__05b922c714a8 (h : P ≤ R) (k : ℕ) (G : Mdl P Q) :
    embR P Q R h k G = phiR P Q R G * detR P Q R h ^ k := by sorry

alias «GlobalTheory».«CharPair».«Down».«embR_eq'» := P2M_GlobalTheory_CharPair_Down_embR_eq__05b922c714a8
