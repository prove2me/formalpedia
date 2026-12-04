-- Prove2me | Theorems.hex_06.hex_c1.Thm_GlobalTheory_T_exists_etaleNbhd_killing_curveCohomologyClass
-- name    : GlobalTheory.T.exists_etaleNbhd_killing_curveCohomologyClass
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:51:37.828402+00:00
-- url     : https://prove2.me/theorems/06c1cc97-1261-54a8-a406-f64d84166a45
-- title:
--   T: exists etale Nbhd killing curve Cohomology Class
-- statement:
--   The T construction uses the exists etale Nbhd killing curve Cohomology Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleNbhdKillingCurveCohomologyClassStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleNbhdKillingCurveCohomologyClassStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e6.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleNbhdKillingCurveCohomologyClass
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_6a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleNbhdKillingCurveCohomologyClassStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_etaleNbhd_killing_curveCohomologyClass : ∀ (q : ℕ) [NeZero q] (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B], IsUnit (q : k) → ∀ f : B, f ≠ 0 → ∀ (n i : ℤ), 0 < n → ∀ x : Ht q (sp B) n i, ∃ (A' : Type) (_ : CommRing A') (_ : Algebra B A'), IsExcisionNbhd B A' f ∧ pull _ (spMap (algebraMap B A')) _ _ x = 0 := by sorry
