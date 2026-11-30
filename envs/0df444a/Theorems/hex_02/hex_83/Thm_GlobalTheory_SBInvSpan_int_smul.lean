-- Prove2me | Theorems.hex_02.hex_83.Thm_GlobalTheory_SBInvSpan_int_smul
-- name    : GlobalTheory.SBInvSpan.int_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:12.498815+00:00
-- url     : https://prove2.me/theorems/028359fe-6e9d-4c73-ae6a-ae2e42512fb6
-- title:
--   SBInv Span: int smul
-- statement:
--   The SBInv Span construction uses the int smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L27-L28

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m p q : Type}

theorem GlobalTheory.SBInvSpan.int_smul {a : k} (ha : a ∈ 𝒪[k]) {X : Matrix m p k} (hX : ∀ i j, X i j ∈ 𝒪[k]) :
    ∀ i j, (a • X) i j ∈ 𝒪[k] := by sorry
