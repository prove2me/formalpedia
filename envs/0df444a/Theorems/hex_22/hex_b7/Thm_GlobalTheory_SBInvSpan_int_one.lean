-- Prove2me | Theorems.hex_22.hex_b7.Thm_GlobalTheory_SBInvSpan_int_one
-- name    : GlobalTheory.SBInvSpan.int_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:13.423697+00:00
-- url     : https://prove2.me/theorems/22b7bc77-7443-4681-af54-7762d5a99c7e
-- title:
--   SBInv Span: int one
-- statement:
--   The SBInv Span construction uses the int one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L32-L35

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

theorem GlobalTheory.SBInvSpan.int_one [DecidableEq m] : ∀ i j, (1 : Matrix m m k) i j ∈ 𝒪[k] := by sorry
