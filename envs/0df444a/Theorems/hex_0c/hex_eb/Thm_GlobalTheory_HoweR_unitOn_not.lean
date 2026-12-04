-- Prove2me | Theorems.hex_0c.hex_eb.Thm_GlobalTheory_HoweR_unitOn_not
-- name    : GlobalTheory.HoweR.unitOn_not
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:20:14.083326+00:00
-- url     : https://prove2.me/theorems/0cebfa13-f998-561c-aff2-15770dfb6141
-- title:
--   Howe R: unit On not
-- statement:
--   The Howe R construction uses the unit On not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymNegTSwap.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymNegTSwap.lean#L27-L32

import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_d5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymNegTSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR

theorem GlobalTheory.HoweR.unitOn_not {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M]
    (s : ι → Bool) (F : ι → ι → Module.End ℂ M) (U : Submodule ℂ M) (h : UnitOn s F U) :
    UnitOn (fun a => !s a) F U := by sorry
