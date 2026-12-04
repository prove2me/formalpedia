-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.RF.rFinMax_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:59:40.411097+00:00
-- url     : https://prove2.me/submissions/316790ca-7cbe-4e0d-bfd3-68bc5f3e7b72

import Mathlib
import Definitions.hex_96.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftM
import Definitions.hex_36.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NotIntDensOfSteps
import Definitions.hex_0e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityUnderRingMap_MemIntegerOfIsIntegralMap
import Definitions.hex_72.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_HaarIdx
import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftFin
import Theorems.hex_16.hex_2a.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_RF_finite_max_of_equiv
import Theorems.hex_d6.hex_9f.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_RF_finite_max_O
import Theorems.hex_96.hex_bd.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_RF_isLocal_R
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_16.hex_14.Thm_PI_NGStepBBW_R_eq_O_of_none
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.RF
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel PI.IntegralDiscriminantMembership
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.RF
theorem _root_.solution : RFinMax := by
  intro F _ _ _ E _ _ _ _ M hOK
  cases hs : M.split with
  | none =>
    exact finite_max_of_equiv (RingEquiv.subringCongr (PI.NGStepBBW.R_eq_O_of_none hs)) (finite_max_O M hOK)
  | some g =>
    haveI := isLocal_R M hOK hs
    refine (Set.finite_singleton (IsLocalRing.maximalIdeal M.R)).subset ?_
    intro m hm
    exact IsLocalRing.eq_maximalIdeal hm
end Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.RF
