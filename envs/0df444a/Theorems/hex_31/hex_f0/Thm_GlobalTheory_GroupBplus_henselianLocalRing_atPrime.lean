-- Prove2me | Theorems.hex_31.hex_f0.Thm_GlobalTheory_GroupBplus_henselianLocalRing_atPrime
-- name    : GlobalTheory.GroupBplus.henselianLocalRing_atPrime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:58:21.181378+00:00
-- url     : https://prove2.me/theorems/31f0ad61-810f-40a8-a40c-4cfccb40f60d
-- title:
--   Group Bplus: henselian Local Ring at Prime
-- statement:
--   The Group Bplus construction uses the henselian Local Ring at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselianLocalRingOfIsAlgClosed.lean#L46-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselianLocalRingOfIsAlgClosed.lean#L46-L57

import Mathlib
import Definitions.hex_26.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianLocalRingOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.GroupBplus

theorem GlobalTheory.GroupBplus.henselianLocalRing_atPrime (A K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [IsAlgClosed K]
    [Algebra A K] [IsFractionRing A K] (q : Ideal A) [q.IsPrime] : HenselianLocalRing (Localization.AtPrime q) := by sorry
