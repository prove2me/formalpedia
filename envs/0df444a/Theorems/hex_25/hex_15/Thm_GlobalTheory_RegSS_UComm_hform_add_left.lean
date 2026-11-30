-- Prove2me | Theorems.hex_25.hex_15.Thm_GlobalTheory_RegSS_UComm_hform_add_left
-- name    : GlobalTheory.RegSS.UComm.hform_add_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:04:16.540523+00:00
-- url     : https://prove2.me/theorems/2515a730-fc0a-43e2-a05b-fd89fa170261
-- title:
--   UComm: hform add left
-- statement:
--   The UComm construction uses the hform add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryGroupCommutantScalars.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryGroupCommutantScalars.lean#L12-L14

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupCommutantScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.UComm
variable {A : Type} [Field A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.RegSS.UComm.hform_add_left (σ : A →+* A) (J : Matrix n n A) (x y z : n → A) :
    hform σ J (x + y) z = hform σ J x z + hform σ J y z := by sorry
