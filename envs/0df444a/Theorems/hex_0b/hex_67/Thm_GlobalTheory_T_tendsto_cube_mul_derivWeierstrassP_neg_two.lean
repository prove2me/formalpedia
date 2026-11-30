-- Prove2me | Theorems.hex_0b.hex_67.Thm_GlobalTheory_T_tendsto_cube_mul_derivWeierstrassP_neg_two
-- name    : GlobalTheory.T.tendsto_cube_mul_derivWeierstrassP_neg_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:54:03.702074+00:00
-- url     : https://prove2.me/theorems/0b6797ac-e159-55f8-94fc-0457f7663f33
-- title:
--   T: tendsto cube mul deriv Weierstrass P neg two
-- statement:
--   The T construction uses the tendsto cube mul deriv Weierstrass P neg two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoCubeMulDerivWeierstrassPNegTwoStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoCubeMulDerivWeierstrassPNegTwoStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ec.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoCubeMulDerivWeierstrassPNegTwo
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_58.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoCubeMulDerivWeierstrassPNegTwoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tendsto_cube_mul_derivWeierstrassP_neg_two : ∀ (L : PeriodPair), Filter.Tendsto (fun z : ℂ => z ^ 3 * L.derivWeierstrassP z) (𝓝[≠] 0) (𝓝 (-2)) := by sorry
