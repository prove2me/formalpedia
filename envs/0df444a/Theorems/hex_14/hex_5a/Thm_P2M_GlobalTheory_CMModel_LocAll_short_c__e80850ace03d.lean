-- Prove2me | Theorems.hex_14.hex_5a.Thm_P2M_GlobalTheory_CMModel_LocAll_short_c__e80850ace03d
-- name    : P2M_GlobalTheory_CMModel_LocAll_short_c__e80850ace03d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:25.971824+00:00
-- url     : https://prove2.me/theorems/145a5222-1613-5ffb-ba3f-c821c8eebc65
-- title:
--   P2 M Global Theory CMModel Loc All short c  e80850ace03d: P2 M Global Theory CMModel Loc All short c  e80850ace03d
-- statement:
--   The P2 M Global Theory CMModel Loc All short c  e80850ace03d construction uses the P2 M Global Theory CMModel Loc All short c  e80850ace03d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticTwistCmCurveModelDiscriminantNegPrimeCu.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticTwistCmCurveModelDiscriminantNegPrimeCu.lean#L33-L36

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_ef.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationNatCastEqOneOfCoprimeStatement
import Definitions.hex_54.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeValuationEqDiscriminantStatement
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralJOfNonrealMultiplierStatement
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassModelUnitDiscriminantAwayFromPStatement
import Definitions.hex_a4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelAtShortOfSixUnitStatement
import Definitions.hex_3b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPOverSquaresPowEightMulStatement
import Definitions.hex_f1.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationTwelfthPowerOfCubeStatement
import Definitions.hex_bd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelAtShortTwistFourMulAddOneStatement
import Definitions.hex_bb.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticTwistCmCurveModelDiscriminantNegPrimeCu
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

theorem P2M_GlobalTheory_CMModel_LocAll_short_c__e80850ace03d (d a b : ℂ) : (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve ℂ).c₄ =
    d ^ 2 * (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℂ).c₄ := by sorry

alias «GlobalTheory».«CMModel».«LocAll».«short_c₄» := P2M_GlobalTheory_CMModel_LocAll_short_c__e80850ace03d
