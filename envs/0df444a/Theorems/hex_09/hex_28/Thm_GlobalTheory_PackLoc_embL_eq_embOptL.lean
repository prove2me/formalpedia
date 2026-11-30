-- Prove2me | Theorems.hex_09.hex_28.Thm_GlobalTheory_PackLoc_embL_eq_embOptL
-- name    : GlobalTheory.PackLoc.embL_eq_embOptL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:51:36.936835+00:00
-- url     : https://prove2.me/theorems/0928692f-87ca-50f0-a17a-58f1c154baba
-- title:
--   Pack Loc: emb L eq emb Opt L
-- statement:
--   The Pack Loc construction uses the emb L eq emb Opt L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EmbLEqEmbOptL.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EmbLEqEmbOptL.lean#L22-L23

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_c2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbLEqEmbOptL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PackLoc

theorem GlobalTheory.PackLoc.embL_eq_embOptL {n : ℕ} (e : Option (Fin n) ≃ Fin (n + 1)) (X : Matrix (Fin n) (Fin n) ℂ) :
    GlobalTheory.SepReal.embL e X = embOptL e X := by sorry
