-- Prove2me | Theorems.hex_17.hex_67.Thm_GlobalTheory_FGDepth_DepthAdd_suppIn_sum
-- name    : GlobalTheory.FGDepth.DepthAdd.suppIn_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:10:57.999976+00:00
-- url     : https://prove2.me/theorems/17673e1d-caf7-598d-8bd9-21ef12146619
-- title:
--   Depth Add: supp In sum
-- statement:
--   The Depth Add construction uses the supp In sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupOperatorDepthMulDisjointColumns.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupOperatorDepthMulDisjointColumns.lean#L88-L90

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_c0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDifferentialOperatorDepthEqIInfMonomiStatement
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth
open GlobalTheory.FGDepth.DepthAdd
noncomputable section
variable {C : Type} [Field C] {σ : Type}

theorem GlobalTheory.FGDepth.DepthAdd.suppIn_sum {T : Set σ} {τ : Type} (s : Finset τ) (f : τ → MvPowerSeries σ C)
    (h : ∀ i ∈ s, SuppIn T (f i)) : SuppIn T (∑ i ∈ s, f i) := by sorry
