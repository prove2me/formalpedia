-- Prove2me | Theorems.hex_23.hex_a5.Thm_GlobalTheory_StabUnfold_isClosedEmbedding_of_preimage_Kg
-- name    : GlobalTheory.StabUnfold.isClosedEmbedding_of_preimage_Kg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:19:31.445084+00:00
-- url     : https://prove2.me/theorems/23a5b1f8-539e-5c72-b616-5f24480465d0
-- title:
--   Stab Unfold: is Closed Embedding of preimage Kg
-- statement:
--   The Stab Unfold construction uses the is Closed Embedding of preimage Kg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsClosedEmbeddingOfCongruenceSubgroupsConj.lean#L47-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsClosedEmbeddingOfCongruenceSubgroupsConj.lean#L47-L71

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingOfCongruenceSubgroupsConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
open GlobalTheory GlobalTheory.StabUnfold

theorem GlobalTheory.StabUnfold.isClosedEmbedding_of_preimage_Kg (I I' : AutInst) (φ : I'.Gf →* I.Gf)
    (h : ∀ (N : ℕ) (g : I'.Gf), g ∈ I'.Kg N ↔ φ g ∈ I.Kg N) : Topology.IsClosedEmbedding φ := by sorry
