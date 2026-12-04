-- Prove2me | Theorems.hex_06.hex_08.Thm_GlobalTheory_Hk3_IntWittBase_val_lt_exp_of_dvdPow_succ
-- name    : GlobalTheory.Hk3.IntWittBase.val_lt_exp_of_dvdPow_succ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:30:14.787879+00:00
-- url     : https://prove2.me/theorems/06086896-61cd-562b-8fcb-a4b2f4fd418e
-- title:
--   Int Witt Base: val lt exp of dvd Pow succ
-- statement:
--   The Int Witt Base construction uses the val lt exp of dvd Pow succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLimitDvdUniformizerPowCauchy.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLimitDvdUniformizerPowCauchy.lean#L14-L23

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_0a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallDvdPow
import Definitions.hex_11.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLimitDvdUniformizerPowCauchy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.IntWittBase
open Formalism.UG GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.IntWittBase.val_lt_exp_of_dvdPow_succ {ϖ x : L}
    (hϖ : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    {N : ℕ} (hx : DvdPow ϖ (N + 1) x) : Valued.v x < WithZero.exp (-(N : ℤ)) := by sorry
