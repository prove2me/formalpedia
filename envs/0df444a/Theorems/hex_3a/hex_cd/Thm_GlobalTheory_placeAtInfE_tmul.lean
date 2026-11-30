-- Prove2me | Theorems.hex_3a.hex_cd.Thm_GlobalTheory_placeAtInfE_tmul
-- name    : GlobalTheory.placeAtInfE_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:43:08.43361+00:00
-- url     : https://prove2.me/theorems/3acdd04f-b2bf-54f6-8bd8-df28415a9bcc
-- title:
--   Global Theory: place At Inf E tmul
-- statement:
--   The Global Theory construction uses the place At Inf E tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormSolutionAdelicFromArchimedean.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormSolutionAdelicFromArchimedean.lean#L88-L89

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_58.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormSolutionAdelicFromArchimedean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
noncomputable section
open GlobalTheory
open Classical
variable (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
variable {F w}
variable (F w) (E : Type) [Field E] [Algebra F E]

theorem GlobalTheory.placeAtInfE_tmul (a : w.Completion) (e : E) :
    placeAtInfE F w E (a ⊗ₜ e) = placeAtInf F w a ⊗ₜ e := by sorry
