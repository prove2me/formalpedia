-- Prove2me | Theorems.hex_1a.hex_ea.Thm_P2M_GlobalTheory_ConjSize_row_mul__0984e668e4bc
-- name    : P2M_GlobalTheory_ConjSize_row_mul__0984e668e4bc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:43:31.082673+00:00
-- url     : https://prove2.me/theorems/1aeac900-1f8a-5af7-aaec-3d7f4eedb0a7
-- title:
--   P2 M Global Theory Conj Size row mul  0984e668e4bc: P2 M Global Theory Conj Size row mul  0984e668e4bc
-- statement:
--   The P2 M Global Theory Conj Size row mul  0984e668e4bc construction uses the P2 M Global Theory Conj Size row mul  0984e668e4bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ArchFlip.lean#L209-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ArchFlip.lean#L209-L211

import Mathlib
import Definitions.hex_c6.hex_4a.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ArchSz
import Definitions.hex_ba.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OppositePathLocalTotalTensorMemCoefficientField
import Definitions.hex_10.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRamifiedCharDetSingularMatrixCosetEqZero
import Definitions.hex_51.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialFourierSumInverseOfLatticeDepth
import Definitions.hex_da.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlLatCongMove
import Definitions.hex_37.hex_64.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsMemKOEqStdFrameMulOfIsPrimFrameFin
import Definitions.hex_03.hex_9d.Def_Development_AutomorphicArithmetic_DivisorFrames_HaarVolKOLeResCardPowOfCongruenceLe
import Definitions.hex_fe.hex_a9.Def_Development_AutomorphicArithmetic_DivisorFrames_UnramifiedCharacterInvariant
import Definitions.hex_c6.hex_8c.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ArchFlip
import Theorems.hex_ca.hex_4d.Thm_GlobalTheory_OddRank_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil ValuativeRel Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasMat
open GlobalTheory GlobalTheory.ConjSize
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {K : Type} [Field K] {ι τ : K →+* ℂ}
variable [MeasurableSpace k] [BorelSpace k]
omit [MeasurableSpace k] [BorelSpace k]

theorem P2M_GlobalTheory_ConjSize_row_mul__0984e668e4bc {A B C : Type} [Fintype B] (Y : Matrix A B k) (M : Matrix B C k) (i : A) : (Y * M).row i = Y.row i ᵥ* M := by sorry

alias «GlobalTheory».«ConjSize».«row_mul'» := P2M_GlobalTheory_ConjSize_row_mul__0984e668e4bc
