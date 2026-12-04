-- Prove2me | Theorems.hex_3b.hex_3a.Thm_GlobalTheory_T_coeff_evalTwoGroups_threeGroups_eq_zero_of_ne_zero
-- name    : GlobalTheory.T.coeff_evalTwoGroups_threeGroups_eq_zero_of_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:41:45.046717+00:00
-- url     : https://prove2.me/theorems/3b3a1bdc-7b63-5e18-b7ec-45bf47474079
-- title:
--   T: coeff eval Two Groups three Groups eq zero of ne zero
-- statement:
--   The T construction uses the coeff eval Two Groups three Groups eq zero of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEvalTwoGroupsThreeGroupsEqZeroOfNeZeroStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEvalTwoGroupsThreeGroupsEqZeroOfNeZeroStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEvalTwoGroupsThreeGroupsEqZeroOfNeZero
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEvalTwoGroupsThreeGroupsEqZeroOfNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_evalTwoGroups_threeGroups_eq_zero_of_ne_zero : ∀ {R : Type} [CommRing R] {d : ℕ} (c : MvPowerSeries (Fin d ⊕ Fin d) R) (a b e : Fin d →₀ ℕ), e ≠ 0 → coeff (Finsupp.sumElim a (Finsupp.sumElim b e)) (at2 c x1 x2) = 0 := by sorry
