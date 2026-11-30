-- Prove2me | Theorems.hex_0c.hex_91.Thm_Formalism_L2_Th1_Top_integral_operator_two_orthogonal
-- name    : Formalism.L2.Th1.Top.integral_operator_two_orthogonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:23:16.837749+00:00
-- url     : https://prove2.me/theorems/0c91c48b-8962-59c4-91e9-5dd6129006b0
-- title:
--   Top: integral operator two orthogonal
-- statement:
--   The Top construction uses the integral operator two orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/IntegralOperatorTwoOrthogonal.lean#L54-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/IntegralOperatorTwoOrthogonal.lean#L54-L54

import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_0c.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_KJoint
import Definitions.hex_cc.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_ThetaZeroJetsCurveHolds
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalL
import Definitions.hex_24.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_IntegralOperatorTwoOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.A (logSer expSer)
open Formalism.G (unitBall)

theorem Formalism.L2.Th1.Top.integral_operator_two_orthogonal : IntOpTwoOrth := by sorry
