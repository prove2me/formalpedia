-- Prove2me | Theorems.hex_39.hex_f0.Thm_GlobalTheory_StandardGramVectors_gram_comb
-- name    : GlobalTheory.StandardGramVectors.gram_comb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:23:48.271194+00:00
-- url     : https://prove2.me/theorems/39f01a50-5fdf-54a7-aa51-8174baa23dd2
-- title:
--   Standard Gram Vectors: gram comb
-- statement:
--   The Standard Gram Vectors construction uses the gram comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAuxiliaryHyperbolicVectors.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAuxiliaryHyperbolicVectors.lean#L56-L63

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_9a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CongrOfSignatureOfAdelicNorm
import Definitions.hex_47.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneTmulSmulEqAddOfAlgebraMapEqAdd
import Definitions.hex_c6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSignatureFromBlocks
import Definitions.hex_90.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAuxiliaryHyperbolicVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StandardGramVectors
open GlobalTheory.FrameComplement GlobalTheory.DetNorm

theorem GlobalTheory.StandardGramVectors.gram_comb {E : Type} [Field E] [NumberField E] [StarRing E] (Y : HSpace E) {c : ℕ} (b : Fin c → Y.V)
    (P : Matrix (Fin c) (Fin c) E) (k l : Fin c) :
    Y.hT (∑ i, P i k • b i) (∑ i, P i l • b i) = (Pᴴ * (Matrix.of fun i l => Y.hT (b i) (b l)) * P) k l := by sorry
