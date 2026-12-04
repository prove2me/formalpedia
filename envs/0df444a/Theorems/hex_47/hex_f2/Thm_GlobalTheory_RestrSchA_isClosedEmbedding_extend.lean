-- Prove2me | Theorems.hex_47.hex_f2.Thm_GlobalTheory_RestrSchA_isClosedEmbedding_extend
-- name    : GlobalTheory.RestrSchA.isClosedEmbedding_extend
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:42:54.864204+00:00
-- url     : https://prove2.me/theorems/47f21182-ec70-5ed7-ac0a-0efb321fc417
-- title:
--   Restr Sch A: is Closed Embedding extend
-- statement:
--   The Restr Sch A construction uses the is Closed Embedding extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendByZeroMemSchA.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendByZeroMemSchA.lean#L46-L49

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.RestrSchA
variable {κ₁ κ : Type} {j : κ₁ → κ}

theorem GlobalTheory.RestrSchA.isClosedEmbedding_extend {M : Type} [TopologicalSpace M] [Zero M] [T2Space M] (hj : Function.Injective j) :
    Topology.IsClosedEmbedding (fun y : κ₁ → M => Function.extend j y 0) := by sorry
