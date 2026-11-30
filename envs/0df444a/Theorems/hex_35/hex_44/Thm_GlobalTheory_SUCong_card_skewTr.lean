-- Prove2me | Theorems.hex_35.hex_44.Thm_GlobalTheory_SUCong_card_skewTr
-- name    : GlobalTheory.SUCong.card_skewTr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:28:01.845215+00:00
-- url     : https://prove2.me/theorems/3544ce17-a16a-5bf2-99ca-75b5cfeaa52b
-- title:
--   SUCong: card skew Tr
-- statement:
--   The SUCong construction uses the card skew Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSkewTraceEq.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSkewTraceEq.lean#L33-L38

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_1e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewTangentReductionStatement
import Definitions.hex_97.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraFiniteCardStatement
import Definitions.hex_92.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormResidueFieldDataStatement
import Definitions.hex_cf.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSkewTraceEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong

theorem GlobalTheory.SUCong.card_skewTr : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q : ℕ), GoodRing S σ ϖ q → GoodForm S σ H → Nat.card (skewTr S σ H ϖ) = q ^ (Fintype.card n ^ 2 - 1) := by sorry
