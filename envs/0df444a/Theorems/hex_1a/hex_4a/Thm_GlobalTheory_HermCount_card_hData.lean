-- Prove2me | Theorems.hex_1a.hex_4a.Thm_GlobalTheory_HermCount_card_hData
-- name    : GlobalTheory.HermCount.card_hData
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:26:26.403581+00:00
-- url     : https://prove2.me/theorems/1a4a9e86-a831-5135-a031-9f74b7a4b188
-- title:
--   Herm Count: card h Data
-- statement:
--   The Herm Count construction uses the card h Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardHermiteDataPowerQ.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardHermiteDataPowerQ.lean#L33-L39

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

theorem GlobalTheory.HermCount.card_hData : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (l : Fin n → ℕ),
    Nat.card (GlobalTheory.HermCount.HData F n l) = Spherical.qF F ^ (∑ i : Fin n, (n - 1 - i.val) * l i) := by sorry
