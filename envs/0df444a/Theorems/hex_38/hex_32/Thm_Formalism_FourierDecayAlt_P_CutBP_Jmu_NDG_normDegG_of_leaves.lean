-- Prove2me | Theorems.hex_38.hex_32.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_normDegG_of_leaves
-- name    : Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.normDegG_of_leaves
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:14:34.276635+00:00
-- url     : https://prove2.me/theorems/38325ddf-1a89-57f4-8aec-7f73302035fa
-- title:
--   NDG: norm Deg G of leaves
-- statement:
--   The NDG construction uses the norm Deg G of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNormDegGCut.lean#L87-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNormDegGCut.lean#L87-L103

import Definitions.hex_a3.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDegG
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_7f.hex_f6.Def_Formalism_PeriodIntegrals_KFinSmooth
import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.normDegG_of_leaves [CompleteSpace Wp] [CompleteSpace Wq] (hJ : NormSquareTransferIdentity) (hC : CoefCC) (hA : BetaInfAbs)
    (hB : BetaInfCoef) (hL : B2.LemmaBAny) (hSch : SchurH) (hK : PI.KFinSmooth) (p : KB.Pl P Wp Wq) :
    NormDegG p := by sorry
