-- Prove2me | Theorems.hex_3f.hex_73.Thm_GlobalTheory_CMModel_j_congr_of_eq
-- name    : GlobalTheory.CMModel.j_congr_of_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:41:50.618898+00:00
-- url     : https://prove2.me/theorems/3f732add-6947-58bb-a485-c5c3b2359f13
-- title:
--   CMModel: j congr of eq
-- statement:
--   The CMModel construction uses the j congr of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmCurveGoodOutsidePrime.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmCurveGoodOutsidePrime.lean#L39-L41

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

theorem GlobalTheory.CMModel.j_congr_of_eq {W W' : WeierstrassCurve ℂ} (h : W = W') [W.IsElliptic] [W'.IsElliptic] :
    W.j = W'.j := by sorry
