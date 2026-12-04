-- Prove2me | Theorems.hex_17.hex_92.Thm_GlobalTheory_Hk3_ResWitt_hform_eq_entry
-- name    : GlobalTheory.Hk3.ResWitt.hform_eq_entry
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:27:11.665928+00:00
-- url     : https://prove2.me/theorems/17923bc9-bbb3-533e-b65c-b1a524cfd759
-- title:
--   Res Witt: hform eq entry
-- statement:
--   The Res Witt construction uses the hform eq entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HermitianIntegralVectorsPairing.lean#L255-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HermitianIntegralVectorsPairing.lean#L255-L259

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_0a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallDvdPow
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
import Definitions.hex_b2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WittFreeTuplesFin
import Definitions.hex_e1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianIntegralVectorsPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.ResWitt
open Formalism.UG GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.ResWitt.hform_eq_entry (σ : L →+* L) {n : ℕ} {ι : Type} (J : Matrix (Fin n) (Fin n) L) (z : ι → Fin n → L) (a b : ι) :
    Formalism.UG.hform σ J (z a) (z b) = (Formalism.UG.cT σ (Matrix.of fun r i => z i r) * J * Matrix.of fun r i => z i r) a b := by sorry
