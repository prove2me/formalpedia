-- Prove2me | Theorems.hex_11.hex_33.Thm_GlobalTheory_T_exists_eq_sum_smul_pow_of_commute_of_separable
-- name    : GlobalTheory.T.exists_eq_sum_smul_pow_of_commute_of_separable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:03:49.843033+00:00
-- url     : https://prove2.me/theorems/1133dac6-6f4e-5db9-bee5-1f6eb15f7050
-- title:
--   T: exists eq sum smul pow of commute of separable
-- statement:
--   The T construction uses the exists eq sum smul pow of commute of separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSumPowOfCommuteStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSumPowOfCommuteStatement.lean#L10-L12

import Mathlib
import Definitions.hex_5e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSumPowOfCommute
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_85.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPointsIntegralAlmostAll
import Definitions.hex_f6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSumPowOfCommuteStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_eq_sum_smul_pow_of_commute_of_separable : ∀ {K : Type} [Field K] {n : ℕ} (g t : Matrix (Fin n) (Fin n) K), g.charpoly.Separable →
    t * g = g * t → ∃ c : Fin n → K, t = ∑ i, c i • g ^ (i : ℕ) := by sorry
