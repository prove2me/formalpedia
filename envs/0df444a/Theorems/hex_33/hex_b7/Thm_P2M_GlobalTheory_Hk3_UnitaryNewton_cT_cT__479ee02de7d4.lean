-- Prove2me | Theorems.hex_33.hex_b7.Thm_P2M_GlobalTheory_Hk3_UnitaryNewton_cT_cT__479ee02de7d4
-- name    : P2M_GlobalTheory_Hk3_UnitaryNewton_cT_cT__479ee02de7d4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:39.405314+00:00
-- url     : https://prove2.me/theorems/33b7308a-f3f9-52c0-8ec4-d414fadab012
-- title:
--   P2 M Global Theory Hk3 Unitary Newton c T c T  479ee02de7d4: P2 M Global Theory Hk3 Unitary Newton c T c T  479ee02de7d4
-- statement:
--   The P2 M Global Theory Hk3 Unitary Newton c T c T  479ee02de7d4 construction uses the P2 M Global Theory Hk3 Unitary Newton c T c T  479ee02de7d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryGroupNewtonLiftStep.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryGroupNewtonLiftStep.lean#L22-L23

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_0a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallDvdPow
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
import Definitions.hex_21.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGroupNewtonLiftStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.UnitaryNewton
open Formalism.UG GlobalTheory.Hk3.IntWitt GlobalTheory.Hk3.IntWittBase
variable {L : Type} [Field L]

theorem P2M_GlobalTheory_Hk3_UnitaryNewton_cT_cT__479ee02de7d4 {σ : L →+* L} (hσ : ∀ x, σ (σ x) = x) {n : ℕ} (A : Matrix (Fin n) (Fin n) L) :
    cT σ (cT σ A) = A := by sorry

alias «GlobalTheory».«Hk3».«UnitaryNewton».«cT_cT'» := P2M_GlobalTheory_Hk3_UnitaryNewton_cT_cT__479ee02de7d4
