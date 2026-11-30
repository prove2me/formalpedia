-- Prove2me | Theorems.hex_34.hex_08.Thm_GlobalTheory_LKRes_glPiEquiv_inv_val
-- name    : GlobalTheory.LKRes.glPiEquiv_inv_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:25:20.516292+00:00
-- url     : https://prove2.me/theorems/3408f475-760a-5a7f-afa8-31df630a1ffc
-- title:
--   LKRes: gl Pi Equiv inv val
-- statement:
--   The LKRes construction uses the gl Pi Equiv inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlPiEquivSymmContinuous.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlPiEquivSymmContinuous.lean#L58-L62

import Mathlib
import Definitions.hex_37.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ShiftTw
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes
open GlobalTheory GlobalTheory.LKRes

theorem GlobalTheory.LKRes.glPiEquiv_inv_val {R S : Type} [CommRing R] [CommRing S] (d n : ℕ) (e : R ≃+* (Fin (d + 1) → S))
    (g : GL (Fin n) R) (i : Fin (d + 1)) (a b : Fin n) :
    (((glPiEquiv d n e g i)⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) a b =
      e (((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b) i := by sorry
