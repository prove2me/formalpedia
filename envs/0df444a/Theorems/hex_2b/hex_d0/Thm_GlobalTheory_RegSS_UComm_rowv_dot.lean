-- Prove2me | Theorems.hex_2b.hex_d0.Thm_GlobalTheory_RegSS_UComm_rowv_dot
-- name    : GlobalTheory.RegSS.UComm.rowv_dot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:03:57.536264+00:00
-- url     : https://prove2.me/theorems/2bd01aa2-cc51-4a21-9586-220e7ccdb13a
-- title:
--   UComm: rowv dot
-- statement:
--   The UComm construction uses the rowv dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryGroupCommutantScalars.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryGroupCommutantScalars.lean#L46-L48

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

theorem GlobalTheory.RegSS.UComm.rowv_dot (σ : A →+* A) (J : Matrix n n A) (v x : n → A) :
    rowv σ J v ⬝ᵥ x = hform σ J v x := by sorry
