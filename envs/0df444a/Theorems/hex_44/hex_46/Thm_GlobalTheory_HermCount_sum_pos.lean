-- Prove2me | Theorems.hex_44.hex_46.Thm_GlobalTheory_HermCount_sum_pos
-- name    : GlobalTheory.HermCount.sum_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:25:56.786928+00:00
-- url     : https://prove2.me/theorems/4446d30b-f655-564c-ab71-3f4f20e32ada
-- title:
--   Herm Count: sum pos
-- statement:
--   The Herm Count construction uses the sum pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardHermiteDataPowerQ.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardHermiteDataPowerQ.lean#L18-L31

import Mathlib
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaExponentHnfGL
import Definitions.hex_32.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardHermiteDataPowerQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic GLnLocal Iwasawa
open scoped ValuativeRel
open GlobalTheory GlobalTheory.HermCount

theorem GlobalTheory.HermCount.sum_pos (n : ℕ) (l : Fin n → ℕ) :
    ∑ p : Pos n, l p.1.1 = ∑ i : Fin n, (n - 1 - i.val) * l i := by sorry
