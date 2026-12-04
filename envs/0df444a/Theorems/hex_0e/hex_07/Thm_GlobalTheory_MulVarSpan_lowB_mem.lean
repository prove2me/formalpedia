-- Prove2me | Theorems.hex_0e.hex_07.Thm_GlobalTheory_MulVarSpan_lowB_mem
-- name    : GlobalTheory.MulVarSpan.lowB_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:34:38.007126+00:00
-- url     : https://prove2.me/theorems/0e078e40-2afe-570b-a4d8-c421241b4997
-- title:
--   Mul Var Span: low B mem
-- statement:
--   The Mul Var Span construction uses the low B mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVariableMultiplicationMemSpanHeisenbergOpera.lean#L51-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVariableMultiplicationMemSpanHeisenbergOpera.lean#L51-L73

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_9c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVariableMultiplicationMemSpanHeisenbergOpera
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.MulVarSpan
variable {P Q R S : ℕ}

theorem GlobalTheory.MulVarSpan.lowB_mem (l : Ln P Q R S) :
    lowB l ∈ Submodule.span ℂ (Set.range (heisOp (P := P) (Q := Q) (R := R) (S := S))) := by sorry
