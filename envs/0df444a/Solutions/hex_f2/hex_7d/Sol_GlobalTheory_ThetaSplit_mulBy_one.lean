-- Prove2me | solution 1 for GlobalTheory.ThetaSplit.mulBy_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T19:07:17.135317+00:00
-- url     : https://prove2.me/submissions/64fd1325-f2c9-4f80-b7cf-d8bfe020f6be

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_66.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaPointsIntegralNormConjugateLawsStatement
import Definitions.hex_c0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_CoeffSubstInvMemOfTwoLeOrder
import Definitions.hex_dd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaValuesVanishAtOddSplitPrime
import Theorems.hex_93.hex_5e.Thm_GlobalTheory_ThetaSplit_pt_lg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_5b.hex_12.Thm_GlobalTheory_CMEndo_pt_lg
import Theorems.hex_eb.hex_a1.Thm_PI_FglPhSplit_Wk_pt_lg
import Theorems.hex_e4.hex_8f.Thm_PI_FglTriFactor_Wk_pt_lg
import Theorems.hex_ee.hex_33.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_pt_lg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaSplit
variable {p : ℕ} [Fact p.Prime] (g : GL3Theta.G1 p) {σ : Type*}
namespace GlobalTheory.ThetaSplit
theorem _root_.solution (h : g.Ok) (i : σ) : g.mulBy 1 (GL3Theta.Xv i) = GL3Theta.Xv i := by
  rw [GL3Theta.G1.mulBy, map_one, one_mul, pt_lg g h (MvPowerSeries.constantCoeff_X i)]
end GlobalTheory.ThetaSplit
