-- Prove2me | Theorems.hex_0f.hex_c9.Thm_GlobalTheory_PiIsotypic_nontrivial_of_isIrreducible
-- name    : GlobalTheory.PiIsotypic.nontrivial_of_isIrreducible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:04:49.542349+00:00
-- url     : https://prove2.me/theorems/0fc97281-eedf-5b95-b4fc-30697c5c6116
-- title:
--   Pi Isotypic: nontrivial of is Irreducible
-- statement:
--   The Pi Isotypic construction uses the nontrivial of is Irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsotypicFactorOfIsIrreduciblePiFiniteGroups.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsotypicFactorOfIsIrreduciblePiFiniteGroups.lean#L7-L13

import Mathlib
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotypicFactorOfIsIrreduciblePiFiniteGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PiIsotypic
open Representation

theorem GlobalTheory.PiIsotypic.nontrivial_of_isIrreducible {K G V : Type} [Field K] [Group G] [AddCommGroup V]
    [Module K V] (ρ : Representation K G V) (h : ρ.IsIrreducible) : Nontrivial V := by sorry
