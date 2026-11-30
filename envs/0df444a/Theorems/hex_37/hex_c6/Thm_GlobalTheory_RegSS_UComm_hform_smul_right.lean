-- Prove2me | Theorems.hex_37.hex_c6.Thm_GlobalTheory_RegSS_UComm_hform_smul_right
-- name    : GlobalTheory.RegSS.UComm.hform_smul_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T07:03:55.866927+00:00
-- url     : https://prove2.me/theorems/37c6e718-3caa-5e84-94c3-af43e3b6b347
-- title:
--   UComm: hform smul right
-- statement:
--   The UComm construction uses the hform smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryGroupCommutantScalars.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryGroupCommutantScalars.lean#L26-L30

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

theorem GlobalTheory.RegSS.UComm.hform_smul_right (σ : A →+* A) (J : Matrix n n A) (c : A) (x y : n → A) :
    hform σ J x (c • y) = c * hform σ J x y := by sorry
