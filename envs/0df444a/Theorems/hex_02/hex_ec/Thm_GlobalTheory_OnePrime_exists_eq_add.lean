-- Prove2me | Theorems.hex_02.hex_ec.Thm_GlobalTheory_OnePrime_exists_eq_add
-- name    : GlobalTheory.OnePrime.exists_eq_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T18:37:31.569994+00:00
-- url     : https://prove2.me/theorems/02ec10ed-7f84-4d0f-94e9-5876b97c9f87
-- title:
--   One Prime: exists eq add
-- statement:
--   The One Prime construction uses the exists eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsUniqueMaximalAbovePlace.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsUniqueMaximalAbovePlace.lean#L79-L85

import Mathlib
import Definitions.hex_88.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_SplitUnramifiedPlaces
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_73.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniqueMaximalAbovePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.OnePrime
open GlobalTheory.IndefiniteRowSideFullHecke.SplitUnramifiedPlaces
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem GlobalTheory.OnePrime.exists_eq_add (w : Place p R) (s : w.Ow) :
    ∃ (r : R) (t : w.Ow), s = w.toOw r + (p : w.Ow) * t := by sorry
