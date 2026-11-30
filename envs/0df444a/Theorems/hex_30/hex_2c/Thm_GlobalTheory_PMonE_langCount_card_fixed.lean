-- Prove2me | Theorems.hex_30.hex_2c.Thm_GlobalTheory_PMonE_langCount_card_fixed
-- name    : GlobalTheory.PMonE.langCount_card_fixed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T18:39:39.497802+00:00
-- url     : https://prove2.me/theorems/302c5de7-f6dd-4c36-8e27-2b7645ef8dc9
-- title:
--   PMon E: lang Count card fixed
-- statement:
--   The PMon E construction uses the lang Count card fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LangCountFrobeniusEqMulVecSolutions.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LangCountFrobeniusEqMulVecSolutions.lean#L11-L24

import Mathlib
import Definitions.hex_9c.hex_08.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MooreNorm
import Definitions.hex_83.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LangXRoot
import Definitions.hex_22.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LangCountFrobeniusEqMulVecSolutions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PMonE
open Polynomial

theorem GlobalTheory.PMonE.langCount_card_fixed (F : Type) [Field F] [IsAlgClosed F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (e : ℕ) (he : 0 < e) : Nat.card {c : F // c ^ p ^ e = c} = p ^ e := by sorry
