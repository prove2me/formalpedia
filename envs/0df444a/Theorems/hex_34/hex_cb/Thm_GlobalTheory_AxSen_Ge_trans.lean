-- Prove2me | Theorems.hex_34.hex_cb.Thm_GlobalTheory_AxSen_Ge_trans
-- name    : GlobalTheory.AxSen.Ge.trans
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:40:11.351926+00:00
-- url     : https://prove2.me/theorems/34cb8771-bdb9-49f7-8edd-0420236117e7
-- title:
--   Ge: trans
-- statement:
--   The Ge construction uses the trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeNatCastIff.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeNatCastIff.lean#L50-L54

import Mathlib
import Definitions.hex_c6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeNatCastIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AxSen
variable {K : Type} [Field K]
variable {A : ValuationSubring K} {ϖ : K}
variable {K : Type} [Field K]
variable {A : ValuationSubring K} {ϖ : K}

theorem GlobalTheory.AxSen.Ge.trans {x y z : K} {q : ℚ}
    (h : _root_.GlobalTheory.AxSen.Ge A ϖ (x - y) q) (h' : _root_.GlobalTheory.AxSen.Ge A ϖ (y - z) q) :
    _root_.GlobalTheory.AxSen.Ge A ϖ (x - z) q := by sorry
