-- Prove2me | Theorems.hex_06.hex_ab.Thm_P2M_GlobalTheory_CMModel_shortTwist_c__f23a9ec13601
-- name    : P2M_GlobalTheory_CMModel_shortTwist_c__f23a9ec13601
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:41:17.284712+00:00
-- url     : https://prove2.me/theorems/06ab44d5-0ebf-5a84-8564-5e3cc963e05c
-- title:
--   P2 M Global Theory CMModel short Twist c  f23a9ec13601: P2 M Global Theory CMModel short Twist c  f23a9ec13601
-- statement:
--   The P2 M Global Theory CMModel short Twist c  f23a9ec13601 construction uses the P2 M Global Theory CMModel short Twist c  f23a9ec13601 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmCurveGoodOutsidePrime.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmCurveGoodOutsidePrime.lean#L25-L28

import Mathlib
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_e9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqrtNegPrimeKernelDatumOfIntegersLatticeStatement
import Definitions.hex_81.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaledLatticeProdDerivWeierstrassPMemStatement
import Definitions.hex_91.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralOfModelAtStatement
import Definitions.hex_1a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationSubringComplexOverPrimeStatement
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralJOfNonrealMultiplierStatement
import Definitions.hex_b9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegersLatticeInvariantsNeZeroStatement
import Definitions.hex_f7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticTwistCmCurveModelDiscriminantNegPrimeCuStatement
import Definitions.hex_b9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMinimalOfDiscrEqUnitMulNegCubeStatement
import Definitions.hex_10.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCastNotMemCubePrimeAdjoinJInvariantSqrtNegStatement
import Definitions.hex_6d.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmCurveGoodOutsidePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField
open GlobalTheory GlobalTheory.CMModel

theorem P2M_GlobalTheory_CMModel_shortTwist_c__f23a9ec13601 (d a b : ℂ) :
    (shortTwist d a b).c₄ = d ^ 2 * (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℂ).c₄ := by sorry

alias «GlobalTheory».«CMModel».«shortTwist_c₄» := P2M_GlobalTheory_CMModel_shortTwist_c__f23a9ec13601
