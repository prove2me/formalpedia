-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.omegaK_add_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:17:09.612849+00:00
-- url     : https://prove2.me/submissions/9601f5b9-1d9e-4277-b14f-ecd23b55b0d5

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO



set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
open Formalism.L2.Th1.CM (omegaK)
namespace GlobalTheory.ThLoc.GoodTwo
theorem _root_.solution (d : ℕ) : omegaK d + conj (omegaK d) = 1 := by
  simp only [omegaK, map_div₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring
end GlobalTheory.ThLoc.GoodTwo
