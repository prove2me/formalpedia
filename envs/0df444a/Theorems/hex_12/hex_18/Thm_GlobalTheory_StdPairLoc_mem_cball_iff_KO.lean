-- Prove2me | Theorems.hex_12.hex_18.Thm_GlobalTheory_StdPairLoc_mem_cball_iff_KO
-- name    : GlobalTheory.StdPairLoc.mem_cball_iff_KO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:00:16.09506+00:00
-- url     : https://prove2.me/theorems/121820ca-0280-559a-8cc6-c65bb0001cf1
-- title:
--   Std Pair Loc: mem cball iff KO
-- statement:
--   The Std Pair Loc construction uses the mem cball iff KO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairFrameBlocksDetAndNegTranspose.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairFrameBlocksDetAndNegTranspose.lean#L52-L56

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_be.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFrameDatumZetaIntegralEqSmaller
import Definitions.hex_1a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFrameBlocksDetAndNegTranspose
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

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

theorem GlobalTheory.StdPairLoc.mem_cball_iff_KO {n p : ℕ} (s : kˣ) {κ : GL (Fin n) k} (hκ : κ ∈ KO k (Fin n)) (N : Matrix (Fin n) (Fin p) k) :
    (∀ i j, (κ.val * N) i j ∈ cball s) ↔ ∀ i j, N i j ∈ cball s := by sorry
