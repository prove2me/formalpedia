-- Prove2me | Theorems.hex_18.hex_eb.Thm_P2M_GlobalTheory_StdPairLoc_blk__mul_68b3229a7072
-- name    : P2M_GlobalTheory_StdPairLoc_blk__mul_68b3229a7072
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:00:47.666803+00:00
-- url     : https://prove2.me/theorems/18ebf9b1-d8a4-5343-8d53-891a3d4f6fe9
-- title:
--   P2 M Global Theory Std Pair Loc blk  mul 68b3229a7072: P2 M Global Theory Std Pair Loc blk  mul 68b3229a7072
-- statement:
--   The P2 M Global Theory Std Pair Loc blk  mul 68b3229a7072 construction uses the P2 M Global Theory Std Pair Loc blk  mul 68b3229a7072 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairFrameBlocksDetAndNegTranspose.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairFrameBlocksDetAndNegTranspose.lean#L22-L24

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_be.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFrameDatumZetaIntegralEqSmaller
import Definitions.hex_1a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFrameBlocksDetAndNegTranspose
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.StdPairLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_StdPairLoc_blk__mul_68b3229a7072 {m m' a a' : ℕ} (M : Matrix (Fin m') (Fin m) k) (X : Matrix (Fin m) (Fin (a + a')) k) :
    blk₂ (M * X) = M * blk₂ X := by sorry

alias «GlobalTheory».«StdPairLoc».«blk₂_mul» := P2M_GlobalTheory_StdPairLoc_blk__mul_68b3229a7072
