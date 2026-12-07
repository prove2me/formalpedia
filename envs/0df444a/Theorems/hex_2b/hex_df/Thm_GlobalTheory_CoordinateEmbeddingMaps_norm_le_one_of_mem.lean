-- Prove2me | Theorems.hex_2b.hex_df.Thm_GlobalTheory_CoordinateEmbeddingMaps_norm_le_one_of_mem
-- name    : GlobalTheory.CoordinateEmbeddingMaps.norm_le_one_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:33:28.357175+00:00
-- url     : https://prove2.me/theorems/2bdfd7e8-555e-5a9a-b398-d61bd3464a0d
-- title:
--   Coordinate Embedding Maps: norm le one of mem
-- statement:
--   The Coordinate Embedding Maps construction uses the norm le one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsTerSide.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsTerSide.lean#L25-L27

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerSide
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CoordinateEmbeddingMaps
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CoordinateEmbeddingMaps.norm_le_one_of_mem {v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F} (a : Fv F v) (h : a ∈ v.adicCompletionIntegers F) :
    ‖a‖ ≤ 1 := by sorry
