-- Prove2me | Theorems.hex_2f.hex_60.Thm_CompanionTheory_D_Upq_Coef_normDegree_bound
-- name    : CompanionTheory.D.Upq.Coef.normDegree_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:00:10.00521+00:00
-- url     : https://prove2.me/theorems/2f60981d-d2ac-5eeb-913e-968324b03339
-- title:
--   Coef: norm Degree bound
-- statement:
--   The Coef construction uses the norm Degree bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/HeckeCoefficientDegrees/NormDeg.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/HeckeCoefficientDegrees/NormDeg.lean#L17-L23

import Mathlib
import Definitions.hex_5f.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSquareTransferIdentityHolds
import Definitions.hex_85.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGBetaInfAbs
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_00.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecLowPf
import Definitions.hex_1f.hex_56.Def_Development_WeilBound_CoreStatements_BetaInfinityCoefficients_BetaInfinityCoefficient
import Definitions.hex_8c.hex_c4.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_SchurOrthogonality_SchurH
import Definitions.hex_42.hex_16.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_UniformCoefficientBounds_FromDS
import Definitions.hex_23.hex_46.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_DecSender
import Definitions.hex_d9.hex_47.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_HeckeCoefficientDegrees_NormDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Coef
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG

theorem CompanionTheory.D.Upq.Coef.normDegree_bound {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
    [FiniteDimensional ℂ Wq] [CompleteSpace Wp] [CompleteSpace Wq] (p : KB.Pl P Wp Wq) :
    NormDegG p := by sorry
