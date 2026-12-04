-- Prove2me | Theorems.hex_30.hex_be.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_rn_zero0
-- name    : Formalism.FourierDecayAlt.P.SliceIntegralLemmas.rn_zero0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:40:37.481644+00:00
-- url     : https://prove2.me/theorems/30be6b0e-3617-5953-abec-c9dfd806316c
-- title:
--   Slice Integral Lemmas: rn zero0
-- statement:
--   The Slice Integral Lemmas construction uses the rn zero0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PointLevelZeroEqEmbedding.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PointLevelZeroEqEmbedding.lean#L42-L49

import Definitions.hex_ad.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProperLeftVariablesDomain
import Definitions.hex_94.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbSplitPt
import Definitions.hex_a3.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhsInt
import Definitions.hex_6a.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentRankOne
import Definitions.hex_05.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastVCastV
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_ba.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiNormalization
import Definitions.hex_c1.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointLevelZeroEqEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.SliceIntegralLemmas.rn_zero0 (x : U.RC k 0 ρ) : U.Rn k 0 ρ x = 1 := by sorry
