-- Prove2me | Theorems.hex_0f.hex_6c.Thm_GlobalTheory_CharPair_ActSFirstBlock_pderiv_mS
-- name    : GlobalTheory.CharPair.ActSFirstBlock.pderiv_mS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:08:03.283771+00:00
-- url     : https://prove2.me/theorems/0f6c0bf0-9018-559b-ba44-6180143aa41f
-- title:
--   Act SFirst Block: pderiv m S
-- statement:
--   The Act SFirst Block construction uses the pderiv m S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointUpperBlock.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointUpperBlock.lean#L71-L79

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_72.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointUpperBlock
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
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.ActSFirstBlock
open GlobalTheory.DefLift.BilFischer

theorem GlobalTheory.CharPair.ActSFirstBlock.pderiv_mS (P Q S : ℕ) (a a' : Fin P) (c : Fin S) (b : Fin Q) :
    pderiv (Sum.inl a', Sum.inr c) (mS P Q S a b) =
      if a = a' then X (Sum.inr b, Sum.inr c) else 0 := by sorry
