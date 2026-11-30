-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.logDerivative_at_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:51:58.825753+00:00
-- url     : https://prove2.me/submissions/1407fafb-85fc-42c2-9106-cde9b8107884

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_a6.hex_80.Thm_Formalism_MainNotions_Lnk_log_deriv_L_eq_quadratic
import Theorems.hex_03.hex_71.Thm_Formalism_MainNotions_Lnk_quadratic_log_deriv_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
variable {eps : ℝ} (Fm : FamP eps) (x : ℝ)
variable {x}
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (i i' : Fm.Ix x) : (Fm.L x i).logDerivativeAtOne = (Fm.L x i').logDerivativeAtOne := by
  rw [(Fm.L x i).logDerivative_at_one_eq, (Fm.L x i').logDerivative_at_one_eq, log_deriv_L_eq_quadratic, log_deriv_L_eq_quadratic]
  exact quadratic_log_deriv_congr (Fm.d_eq x i i') _ _ _
end Formalism.MainNotions.Lnk
