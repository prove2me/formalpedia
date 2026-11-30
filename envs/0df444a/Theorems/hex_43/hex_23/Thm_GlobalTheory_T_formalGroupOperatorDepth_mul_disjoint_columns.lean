-- Prove2me | Theorems.hex_43.hex_23.Thm_GlobalTheory_T_formalGroupOperatorDepth_mul_disjoint_columns
-- name    : GlobalTheory.T.formalGroupOperatorDepth_mul_disjoint_columns
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:36:30.953591+00:00
-- url     : https://prove2.me/theorems/43235027-e6ca-553d-9d6f-f110111e7216
-- title:
--   T: formal Group Operator Depth mul disjoint columns
-- statement:
--   The T construction uses the formal Group Operator Depth mul disjoint columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupOperatorDepthMulDisjointColumnsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupOperatorDepthMulDisjointColumnsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_f9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumnsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.formalGroupOperatorDepth_mul_disjoint_columns : ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (κ : Type) [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (G : ∀ b, LogFGL v (d b)) (ι : κ → Type) [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)] (u : ∀ b, ι b → Fin (d b) → C) (S : Set κ) (P Q : MvPolynomial (Σ b, ι b) C), (∀ x ∈ P.vars, x.1 ∈ S) → (∀ x ∈ Q.vars, x.1 ∉ S) → depth G u (P * Q) = depth G u P + depth G u Q := by sorry
