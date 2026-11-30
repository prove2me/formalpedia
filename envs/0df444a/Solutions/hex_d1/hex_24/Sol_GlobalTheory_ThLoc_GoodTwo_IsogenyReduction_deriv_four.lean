-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.IsogenyReduction.deriv_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:04:03.194908+00:00
-- url     : https://prove2.me/submissions/4fff3dc2-c337-4207-94a5-e694e7adc769

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_f5.hex_42.Thm_GlobalTheory_ThLoc_GoodTwo_IsogenyReduction_hasDerivAt_P
import Theorems.hex_15.hex_c4.Thm_GlobalTheory_ThLoc_GoodTwo_IsogenyReduction_deriv_three
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_a8.hex_86.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_hasDerivAt_P
import Theorems.hex_28.hex_a5.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_isOpen_compl
import Theorems.hex_9a.hex_3d.Thm_Formalism_L2_Th1_F_PDeriv_hasDerivAt_P
import Theorems.hex_61.hex_4f.Thm_Formalism_L2_Th1_F_PeriodLatticeBasisLemmas_isOpen_compl
import Theorems.hex_4a.hex_6b.Thm_Formalism_L2_Th1_F_WeierstrassZetaQuasiPeriod_isOpen_compl
import Theorems.hex_d9.hex_86.Thm_Formalism_L2_Th1_F_pSecond
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul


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
open GlobalTheory.ThLoc.GoodTwo.IsogenyReduction
namespace GlobalTheory.ThLoc.GoodTwo.IsogenyReduction
theorem _root_.solution (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (deriv (deriv L.derivWeierstrassP)) z =
      12 * L.derivWeierstrassP z ^ 2 + 12 * L.weierstrassP z * (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) := by
  have hev : deriv (deriv L.derivWeierstrassP) =ᶠ[𝓝 z]
      fun w => 12 * L.weierstrassP w * L.derivWeierstrassP w := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw using deriv_three L hw
  rw [hev.deriv_eq]
  have hP := hasDerivAt_P L hz
  have hQ := Formalism.L2.Th1.F.pSecond L z hz
  have h2 := (hP.const_mul 12).mul hQ
  have hfun : (fun w => 12 * L.weierstrassP w * L.derivWeierstrassP w) =
      (fun y => 12 * L.weierstrassP y) * L.derivWeierstrassP := by
    funext w; rfl
  rw [hfun, h2.deriv]
  ring
end GlobalTheory.ThLoc.GoodTwo.IsogenyReduction
