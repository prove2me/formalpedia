-- Prove2me | Theorems.hex_11.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_BT_OrderApi_mem_indOrder
-- name    : GlobalTheory.CompanionTheory.Ar.BT.OrderApi.mem_indOrder
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:39:51.917686+00:00
-- url     : https://prove2.me/theorems/111fe613-791e-5fb9-9284-b89192b89b5b
-- title:
--   Order Api: mem ind Order
-- statement:
--   The Order Api construction uses the mem ind Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/TranslateMemIndOrder.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/TranslateMemIndOrder.lean#L53-L54

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]
open GlobalTheory.CompanionTheory.Ar.BT.OrderApi

theorem GlobalTheory.CompanionTheory.Ar.BT.OrderApi.mem_indOrder (ι : H →* T) (A : Subalgebra R (H → R)) (f : T → R) :
    f ∈ indOrder ι A ↔ ∀ t, (fun h => f (t * ι h)) ∈ A := by sorry
