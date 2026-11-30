-- Prove2me | Theorems.hex_2a.hex_63.Thm_GlobalTheory_SBInvSpan_boxInd_mem_SB
-- name    : GlobalTheory.SBInvSpan.boxInd_mem_SB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:02.181834+00:00
-- url     : https://prove2.me/theorems/2a63e288-d34f-53b1-b429-fcf04056e3e6
-- title:
--   SBInv Span: box Ind mem SB
-- statement:
--   The SBInv Span construction uses the box Ind mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L217-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L217-L237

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
variable {m p : Type} [Fintype m] [Fintype p]

theorem GlobalTheory.SBInvSpan.boxInd_mem_SB {t : k} (ht : t ≠ 0) (X' : Matrix m p k) : boxInd t X' ∈ SB (Matrix m p k) := by sorry
