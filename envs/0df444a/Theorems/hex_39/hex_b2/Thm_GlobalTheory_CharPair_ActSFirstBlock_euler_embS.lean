-- Prove2me | Theorems.hex_39.hex_b2.Thm_GlobalTheory_CharPair_ActSFirstBlock_euler_embS
-- name    : GlobalTheory.CharPair.ActSFirstBlock.euler_embS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:03:06.22661+00:00
-- url     : https://prove2.me/theorems/39b26e74-375c-59e7-a499-395aa1374fdd
-- title:
--   Act SFirst Block: euler emb S
-- statement:
--   The Act SFirst Block construction uses the euler emb S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointUpperBlock.lean#L81-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointUpperBlock.lean#L81-L92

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

theorem GlobalTheory.CharPair.ActSFirstBlock.euler_embS (P Q S : ℕ) (h : Q ≤ S) (k' : ℕ) (a a' : Fin P) (G : Mdl P Q) :
    ∑ c : Fin S, X (Sum.inl a, Sum.inr c) * pderiv (Sum.inl a', Sum.inr c) (embS P Q S h k' G) =
      embS P Q S h k' (∑ b, X (a, b) * pderiv (a', b) G) := by sorry
