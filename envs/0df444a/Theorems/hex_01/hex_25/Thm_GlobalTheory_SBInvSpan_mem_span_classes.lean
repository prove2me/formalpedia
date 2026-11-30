-- Prove2me | Theorems.hex_01.hex_25.Thm_GlobalTheory_SBInvSpan_mem_span_classes
-- name    : GlobalTheory.SBInvSpan.mem_span_classes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:00.426589+00:00
-- url     : https://prove2.me/theorems/0125ebce-e1ee-575d-a101-4b1637ac22c6
-- title:
--   SBInv Span: mem span classes
-- statement:
--   The SBInv Span construction uses the mem span classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L255-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L255-L283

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
open Classical

theorem GlobalTheory.SBInvSpan.mem_span_classes {T : Type} [TopologicalSpace T] (R : T → T → Prop) (hR : Equivalence R)
    (hopen : ∀ x, IsOpen {y | R x y}) (f : T → ℂ) (hf : HasCompactSupport f)
    (hconst : ∀ x y, R x y → f y = f x) :
    f ∈ Submodule.span ℂ {g : T → ℂ | ∃ x, g = fun y => if R x y then 1 else 0} := by sorry
