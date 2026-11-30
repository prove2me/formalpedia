-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.GamL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:46:32.843328+00:00
-- url     : https://prove2.me/submissions/9215b60d-4b9a-44ef-8bbb-3a16878fe425

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_96.hex_2a.Thm_Formalism_MainNotions_Lnk_sc_eq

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
theorem _root_.solution (hx : Fm.x1 < x) (i i' : Fm.Ix x) : GamL (Fm.L x i) = GamL (Fm.L x i') := by
  have hm : ((Fm.D x i).R.m : ℝ) = ((Fm.D x i').R.m : ℝ) := by rw [Fm.R_eq x i i']
  have hf : ((Fm.D x i).R.f : ℝ) = ((Fm.D x i').R.f : ℝ) := by rw [Fm.R_eq x i i']
  unfold GamL
  rw [Fm.CGam_eq x i, Fm.CGam_eq x i', hm, hf, sc_eq Fm hx i i']
end Formalism.MainNotions.Lnk
