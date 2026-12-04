-- Prove2me | Theorems.hex_32.hex_c2.Thm_GlobalTheory_Hk3_HoweG_gram_entry_eq_hform
-- name    : GlobalTheory.Hk3.HoweG.gram_entry_eq_hform
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:30:32.849827+00:00
-- url     : https://prove2.me/theorems/32c220b7-3c98-5327-86d8-de16979d3c85
-- title:
--   Howe G: gram entry eq hform
-- statement:
--   The Howe G construction uses the gram entry eq hform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GramDifferenceEntryMemUniformizerPowIntegers.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GramDifferenceEntryMemUniformizerPowIntegers.lean#L9-L17

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GramDifferenceEntryMemUniformizerPowIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweG

theorem GlobalTheory.Hk3.HoweG.gram_entry_eq_hform {L : Type} [Field L] (σ : L →+* L) {n n' r : ℕ}
    (J : Matrix (Fin n') (Fin n') L) (z : Matrix (Fin n') (Fin n) L) (M : Matrix (Fin n) (Fin r) L) (j k : Fin r) :
    (Formalism.UG.cT σ (z * M) * J * (z * M)) j k =
      Formalism.UG.hform σ J (z *ᵥ fun i => M i j) (z *ᵥ fun i => M i k) := by sorry
