-- Prove2me | Theorems.hex_16.hex_e8.Thm_GroundTheory_FunctionField_Place_exists_lift_basis
-- name    : GroundTheory.FunctionField.Place.exists_lift_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:09:46.179897+00:00
-- url     : https://prove2.me/theorems/16e84070-e9d7-426d-b1d7-4b883632dfbf
-- title:
--   Place: exists lift basis
-- statement:
--   The Place construction uses the exists lift basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L137-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L137-L154

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
open GroundTheory.FunctionField.Place
variable [IsFunctionField k K]

theorem GroundTheory.FunctionField.Place.exists_lift_basis (v : Place k K) :
    ∃ s : Fin v.deg → K, (∀ α, v.valuation (s α) ≤ 1) ∧
      ∀ d : Fin v.deg → k, v.valuation (∑ α, algebraMap k K (d α) * s α) < 1 → d = 0 := by sorry
