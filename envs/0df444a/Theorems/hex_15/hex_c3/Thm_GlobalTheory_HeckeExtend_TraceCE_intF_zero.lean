-- Prove2me | Theorems.hex_15.hex_c3.Thm_GlobalTheory_HeckeExtend_TraceCE_intF_zero
-- name    : GlobalTheory.HeckeExtend.TraceCE.intF_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:16:01.684087+00:00
-- url     : https://prove2.me/theorems/15c37535-f887-5e80-9afc-82f7eac04dd8
-- title:
--   Trace CE: int F zero
-- statement:
--   The Trace CE construction uses the int F zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankSmulMemAdelesFiniteMultipleOfTensorCongru.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankSmulMemAdelesFiniteMultipleOfTensorCongru.lean#L26-L26

import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_23.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSmulMemAdelesFiniteMultipleOfTensorCongru
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
noncomputable section
open GlobalTheory GlobalTheory.HeckeExtend GlobalTheory.HeckeExtend.TraceCE
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HeckeExtend.TraceCE.intF_zero : (0 : AF F) ∈ intF F 1 := by sorry
