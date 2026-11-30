-- Prove2me | Theorems.hex_45.hex_47.Thm_GlobalTheory_exists_pow_eq_one_isUnit_one_sub_pow
-- name    : GlobalTheory.exists_pow_eq_one_isUnit_one_sub_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:48:17.661409+00:00
-- url     : https://prove2.me/theorems/45478be9-667a-5601-92b6-0b97637ec168
-- title:
--   Global Theory: exists pow eq one is Unit one sub pow
-- statement:
--   The Global Theory construction uses the exists pow eq one is Unit one sub pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowEqOneIsUnitOneSubPow.lean#L5-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowEqOneIsUnitOneSubPow.lean#L5-L33

import Mathlib
import Definitions.hex_7d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOneIsUnitOneSubPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_pow_eq_one_isUnit_one_sub_pow (T : Type) [CommRing T] [IsDomain T] (q : ℕ) (hq0 : 0 < q) (hq : IsUnit (q : T))
    (hT : ∀ f : Polynomial T, f.Monic → 0 < f.natDegree → ∃ x : T, f.eval x = 0) :
    ∃ ζ : T, ζ ^ q = 1 ∧ ∀ k : ℕ, 0 < k → k < q → IsUnit (1 - ζ ^ k) := by sorry
