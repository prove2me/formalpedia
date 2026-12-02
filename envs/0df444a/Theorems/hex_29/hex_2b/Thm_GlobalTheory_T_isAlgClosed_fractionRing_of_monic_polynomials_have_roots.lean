-- Prove2me | Theorems.hex_29.hex_2b.Thm_GlobalTheory_T_isAlgClosed_fractionRing_of_monic_polynomials_have_roots
-- name    : GlobalTheory.T.isAlgClosed_fractionRing_of_monic_polynomials_have_roots
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:39:12.612392+00:00
-- url     : https://prove2.me/theorems/292b5c63-e92e-5c0a-ba23-95a8d633e18e
-- title:
--   T: is Alg Closed fraction Ring of monic polynomials have roots
-- statement:
--   The T construction uses the is Alg Closed fraction Ring of monic polynomials have roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgClosedFractionRingOfMonicPolynomialsHaveRooStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgClosedFractionRingOfMonicPolynomialsHaveRooStatement.lean#L7-L8

import Mathlib
import Definitions.hex_53.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRingOfMonicPolynomialsHaveRoo
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_63.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRingOfMonicPolynomialsHaveRooStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isAlgClosed_fractionRing_of_monic_polynomials_have_roots : ∀ (A : Type) [CommRing A] [IsDomain A], AIC A → IsAlgClosed (FractionRing A) := by sorry
