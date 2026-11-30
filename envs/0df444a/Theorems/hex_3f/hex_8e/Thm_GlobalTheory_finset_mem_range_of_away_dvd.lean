-- Prove2me | Theorems.hex_3f.hex_8e.Thm_GlobalTheory_finset_mem_range_of_away_dvd
-- name    : GlobalTheory.finset_mem_range_of_away_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:50.796947+00:00
-- url     : https://prove2.me/theorems/3f8e23d0-8a3c-4c2e-8678-9fdd8f194f1d
-- title:
--   Global Theory: finset mem range of away dvd
-- statement:
--   The Global Theory construction uses the finset mem range of away dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsetMemRangeLocalizationAwayOfDvd.lean#L5-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsetMemRangeLocalizationAwayOfDvd.lean#L5-L36

import Mathlib
import Definitions.hex_c5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsetMemRangeLocalizationAwayOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.finset_mem_range_of_away_dvd (R : Type) [CommRing R] (𝔭 : Ideal R) [𝔭.IsPrime]
    (F : Finset (Localization.AtPrime 𝔭)) :
    ∃ s ∉ 𝔭, ∀ (c : R), s ∣ c → ∀ κ : Localization.Away c →+* Localization.AtPrime 𝔭,
      κ.comp (algebraMap R (Localization.Away c)) = algebraMap R (Localization.AtPrime 𝔭) →
        ∀ x ∈ F, x ∈ κ.range := by sorry
