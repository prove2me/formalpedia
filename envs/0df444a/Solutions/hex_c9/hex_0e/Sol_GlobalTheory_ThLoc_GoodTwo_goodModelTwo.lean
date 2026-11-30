-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.goodModelTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:43:53.31913+00:00
-- url     : https://prove2.me/submissions/b698d2bc-1657-43c5-92a1-f8ad3ba9f66a

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_db.hex_8e.Thm_GlobalTheory_ThLoc_GoodTwo_full_of_normPow
import Theorems.hex_bc.hex_60.Thm_GlobalTheory_ThLoc_GoodTwo_isPrincipal_pow_prime_over_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
namespace GlobalTheory.ThLoc.GoodTwo
theorem _root_.solution : Formalism.L2.Th1.Top.GoodModelTwo := full_of_normPow isPrincipal_pow_prime_over_two
end GlobalTheory.ThLoc.GoodTwo
