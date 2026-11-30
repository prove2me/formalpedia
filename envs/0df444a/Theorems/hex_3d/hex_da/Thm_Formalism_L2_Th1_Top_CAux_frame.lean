-- Prove2me | Theorems.hex_3d.hex_da.Thm_Formalism_L2_Th1_Top_CAux_frame
-- name    : Formalism.L2.Th1.Top.CAux.frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:06:35.630227+00:00
-- url     : https://prove2.me/theorems/3ddaeb6e-06c9-5fbf-ba26-3ed5733470cc
-- title:
--   CAux: frame
-- statement:
--   The CAux construction uses the frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/ThmBGaussOrthOf.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/ThmBGaussOrthOf.lean#L60-L65

import Definitions.hex_50.hex_6b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementC
import Definitions.hex_70.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalD
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.L2.Th1.G (linSub sqSum betaPair)
open Formalism.L2.Th1.D (GaussNormEstimates.normZ_lt GaussNormEstimates.normZ_one)
open Formalism.G (unitBall)
open Formalism.L2.Th1.Top.CAux
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.Th1.Top.CAux.frame (L : PeriodPair) (ι : ℂ ≃+* ℂ_[p]) (hW : IntCurve (curveL p L ι)) :
    Formalism.L2.Th1.C.IsLogPair (logSer (curveL p L ι)) (expSer (curveL p L ι)) ∧
    Formalism.L2.Th1.C.IsOneUnit (unitBall ℂ_[p]) (PowerSeries.derivative ℂ_[p] (logSer (curveL p L ι))) ∧
    PowerSeries.constantCoeff (phC p L ι) = 0 := by sorry
