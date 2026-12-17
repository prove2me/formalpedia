-- Prove2me | Theorems.hex_46.hex_f4.Thm_GlobalTheory_T_exists_regular_quotient_near_prime_finiteType_int
-- name    : GlobalTheory.T.exists_regular_quotient_near_prime_finiteType_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:39:58.211884+00:00
-- url     : https://prove2.me/theorems/46f45b0f-9a61-52e7-9720-d003ef9cea2c
-- title:
--   T: exists regular quotient near prime finite Type int
-- statement:
--   The T construction uses the exists regular quotient near prime finite Type int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRegularQuotientNearPrimeFiniteTypeIntStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRegularQuotientNearPrimeFiniteTypeIntStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularQuotientNearPrimeFiniteTypeInt
import Mathlib
import Definitions.hex_25.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularQuotientNearPrimeFiniteTypeIntStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_regular_quotient_near_prime_finiteType_int : ∀ (B : Type) [CommRing B] [Algebra.FiniteType ℤ B] (p : Ideal B) [p.IsPrime], ∃ g, g ∉ p ∧ ∀ (q : Ideal B) [q.IsPrime], p ≤ q → g ∉ q → IsRegularLocalRing (Localization.AtPrime q ⧸ p.map (algebraMap B (Localization.AtPrime q))) := by sorry
