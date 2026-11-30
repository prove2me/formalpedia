-- Prove2me | Theorems.hex_47.hex_65.Thm_GlobalTheory_DirectedNoeth_isNoetherianRing_completion
-- name    : GlobalTheory.DirectedNoeth.isNoetherianRing_completion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:55:03.274085+00:00
-- url     : https://prove2.me/theorems/4765aedd-032d-5c57-9563-6752f509c7be
-- title:
--   Directed Noeth: is Noetherian Ring completion
-- statement:
--   The Directed Noeth construction uses the is Noetherian Ring completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsNoetherianRingOfDirectedPureUnion.lean#L72-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsNoetherianRingOfDirectedPureUnion.lean#L72-L82

import Mathlib
import Definitions.hex_a0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsNoetherianRingOfIsAdicComplete
import Definitions.hex_d9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsNoetherianRingOfDirectedPureUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.DirectedNoeth
variable {S : Type} [CommRing S] [IsLocalRing S]

theorem GlobalTheory.DirectedNoeth.isNoetherianRing_completion (hfg : (maximalIdeal S).FG) :
    IsNoetherianRing (AdicCompletion (maximalIdeal S) S) := by sorry
