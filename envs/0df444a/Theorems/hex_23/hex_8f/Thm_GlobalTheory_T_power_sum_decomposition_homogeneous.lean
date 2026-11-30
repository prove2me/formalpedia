-- Prove2me | Theorems.hex_23.hex_8f.Thm_GlobalTheory_T_power_sum_decomposition_homogeneous
-- name    : GlobalTheory.T.power_sum_decomposition_homogeneous
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:33:12.729641+00:00
-- url     : https://prove2.me/theorems/238fa206-f654-4db3-844d-1699356775a6
-- title:
--   T: power sum decomposition homogeneous
-- statement:
--   The T construction uses the power sum decomposition homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSumDecompositionHomogeneousStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSumDecompositionHomogeneousStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneous
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_2f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneousStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.power_sum_decomposition_homogeneous : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (F : Pol ι N), F.IsHomogeneous (dimFl ι N + 1) → ∃ Q : ι → ℕ → Pol ι N, (∀ τ k, 1 ≤ k → k ≤ N → (Q τ k).IsHomogeneous (dimFl ι N + 1 - k)) ∧ F = ∑ τ : ι, ∑ k ∈ Finset.Icc 1 N, pSum τ k * Q τ k := by sorry
