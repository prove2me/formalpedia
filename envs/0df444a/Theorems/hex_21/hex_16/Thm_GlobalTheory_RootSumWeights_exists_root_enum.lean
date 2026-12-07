-- Prove2me | Theorems.hex_21.hex_16.Thm_GlobalTheory_RootSumWeights_exists_root_enum
-- name    : GlobalTheory.RootSumWeights.exists_root_enum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:39:07.000694+00:00
-- url     : https://prove2.me/theorems/21163caf-7f65-5b23-86e8-92ba93c06be9
-- title:
--   Root Sum Weights: exists root enum
-- statement:
--   The Root Sum Weights construction uses the exists root enum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MarkWeightedFixedPointDefinitePairOddOfCounts.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MarkWeightedFixedPointDefinitePairOddOfCounts.lean#L14-L30

import Mathlib
import Definitions.hex_5f.hex_17.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DPairOneIrr
import Definitions.hex_cf.hex_c7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MarkWeightedFixedPointEqDefinitePairOdd
import Definitions.hex_3a.hex_49.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FinitelyManyMarkedClassesTermDegreeOne
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedFieldPairsEquivDefiniteFieldPairsOdd
import Definitions.hex_52.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedRootRealSignatureOne
import Definitions.hex_78.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DotConjTransposeMulMul
import Definitions.hex_72.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkWeightedFixedPointDefinitePairOddOfCounts
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.LKDef
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RootSumWeights

theorem GlobalTheory.RootSumWeights.exists_root_enum {F : Type} [Field F] (τ : F →+* ℂ) (n : ℕ) :
    ∃ sel : Fin n → Polynomial F → ℂ, ∀ P : Polynomial F, P.Monic → P.natDegree = n →
      (P.map τ).roots = Finset.univ.val.map fun i => sel i P := by sorry
