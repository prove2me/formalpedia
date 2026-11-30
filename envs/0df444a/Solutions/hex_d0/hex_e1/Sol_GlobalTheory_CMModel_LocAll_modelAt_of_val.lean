-- Prove2me | solution 1 for GlobalTheory.CMModel.LocAll.modelAt_of_val
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:46:23.463763+00:00
-- url     : https://prove2.me/submissions/26cc2310-ceba-4b81-9249-af5d8c2e94e6

import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_54.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeValuationEqDiscriminantStatement
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralJOfNonrealMultiplierStatement
import Definitions.hex_a4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelAtShortOfSixUnitStatement
import Definitions.hex_bd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelAtShortTwistFourMulAddOneStatement
import Definitions.hex_3b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPOverSquaresPowEightMulStatement
import Definitions.hex_bb.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticTwistCmCurveModelDiscriminantNegPrimeCu
import Definitions.hex_ef.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationNatCastEqOneOfCoprimeStatement
import Definitions.hex_f1.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationTwelfthPowerOfCubeStatement
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassModelUnitDiscriminantAwayFromPStatement
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Mathlib
import Mathlib.Tactic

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
open GlobalTheory GlobalTheory.CMModel GlobalTheory.CMModel.LocAll
theorem _root_.solution {V : ValuationSubring ℂ} {F : IntermediateField ℚ ℂ} {W : WeierstrassCurve ℂ} {D D' : ℂ}
    (h : ModelAt V F W D) (hv : V.valuation D = V.valuation D') : ModelAt V F W D'  := by
  intros
  simp_all [ModelAt]
  done

