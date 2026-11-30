-- Prove2me | Theorems.hex_1c.hex_c0.Thm_GlobalTheory_RegSS_UComm_proj_mulVec
-- name    : GlobalTheory.RegSS.UComm.proj_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T07:03:20.254615+00:00
-- url     : https://prove2.me/theorems/1cc0086a-8d38-56d6-aab6-53a2ce2dba23
-- title:
--   UComm: proj mul Vec
-- statement:
--   The UComm construction uses the proj mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryGroupCommutantScalars.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryGroupCommutantScalars.lean#L57-L59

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

theorem GlobalTheory.RegSS.UComm.proj_mulVec (σ : A →+* A) (J : Matrix n n A) (v x : n → A) :
    proj σ J v *ᵥ x = hform σ J v x • v := by sorry
