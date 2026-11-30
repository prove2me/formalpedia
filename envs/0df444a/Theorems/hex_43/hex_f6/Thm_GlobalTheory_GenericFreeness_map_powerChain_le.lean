-- Prove2me | Theorems.hex_43.hex_f6.Thm_GlobalTheory_GenericFreeness_map_powerChain_le
-- name    : GlobalTheory.GenericFreeness.map_powerChain_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:42:09.328232+00:00
-- url     : https://prove2.me/theorems/43f6888c-2b8a-5e5b-9db7-e026557740c4
-- title:
--   Generic Freeness: map power Chain le
-- statement:
--   The Generic Freeness construction uses the map power Chain le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L220-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L220-L227

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {T : Type*} [CommRing T] [Algebra R T]
  {M : Type*} [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M]

theorem GlobalTheory.GenericFreeness.map_powerChain_le (t : Module.End T M) (N : Submodule T M) (d : ℕ) :
    (powerChain t N d).map t ≤ powerChain t N (d + 1) := by sorry
