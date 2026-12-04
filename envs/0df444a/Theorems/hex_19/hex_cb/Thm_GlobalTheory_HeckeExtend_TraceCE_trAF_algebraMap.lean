-- Prove2me | Theorems.hex_19.hex_cb.Thm_GlobalTheory_HeckeExtend_TraceCE_trAF_algebraMap
-- name    : GlobalTheory.HeckeExtend.TraceCE.trAF_algebraMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:16:11.959614+00:00
-- url     : https://prove2.me/theorems/19cbb5c7-3c52-5ddd-9238-6804584bd359
-- title:
--   Trace CE: tr AF algebra Map
-- statement:
--   The Trace CE construction uses the tr AF algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankSmulMemAdelesFiniteMultipleOfTensorCongru.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankSmulMemAdelesFiniteMultipleOfTensorCongru.lean#L58-L63

import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_23.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSmulMemAdelesFiniteMultipleOfTensorCongru
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.HeckeExtend.TraceCE.trAF_algebraMap (x : AF F) :
    trAF (algebraMap (AF F) (AF F ⊗[F] E) x) = Module.finrank F E • x := by sorry
