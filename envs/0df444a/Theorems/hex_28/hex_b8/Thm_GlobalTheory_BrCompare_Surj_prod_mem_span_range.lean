-- Prove2me | Theorems.hex_28.hex_b8.Thm_GlobalTheory_BrCompare_Surj_prod_mem_span_range
-- name    : GlobalTheory.BrCompare.Surj.prod_mem_span_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:37:05.598772+00:00
-- url     : https://prove2.me/theorems/28b8a39d-d49c-59d1-bbd4-04b2985ebd11
-- title:
--   Surj: prod mem span range
-- statement:
--   The Surj construction uses the prod mem span range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylSpannedByInterlacing.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylSpannedByInterlacing.lean#L34-L43

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_69.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylSpannedByInterlacing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
noncomputable section
open GlobalTheory GlobalTheory.BrCompare GlobalTheory.BrCompare.Surj
open GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators
variable {K : Type} [Field K]

theorem GlobalTheory.BrCompare.Surj.prod_mem_span_range {A ι : Type} [CommRing A] [Algebra K A] [Fintype ι] {J : ι → Type}
    (f : ∀ i, J i → A) (x : ι → A) (hx : ∀ i, x i ∈ Submodule.span K (Set.range (f i))) :
    ∏ i, x i ∈ Submodule.span K (Set.range fun t : ∀ i, J i => ∏ i, f i (t i)) := by sorry
