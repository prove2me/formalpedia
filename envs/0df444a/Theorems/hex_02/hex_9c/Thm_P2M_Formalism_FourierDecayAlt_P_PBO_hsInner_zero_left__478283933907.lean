-- Prove2me | Theorems.hex_02.hex_9c.Thm_P2M_Formalism_FourierDecayAlt_P_PBO_hsInner_zero_left__478283933907
-- name    : P2M_Formalism_FourierDecayAlt_P_PBO_hsInner_zero_left__478283933907
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:18:38.610686+00:00
-- url     : https://prove2.me/theorems/029c44c2-1ad5-5caf-b8b8-9d27529e6c37
-- title:
--   P2 M Formalism Fourier Decay Alt P PBO hs Inner zero left  478283933907: P2 M Formalism Fourier Decay Alt P PBO hs Inner zero left  478283933907
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBO hs Inner zero left  478283933907 construction uses the P2 M Formalism Fourier Decay Alt P PBO hs Inner zero left  478283933907 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StandardPairingDecay.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StandardPairingDecay.lean#L17-L22

import Definitions.hex_4f.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableOfDecay4
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_ec.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousZetaL
import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSettingBis
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_33.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingDecay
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5

theorem P2M_Formalism_FourierDecayAlt_P_PBO_hsInner_zero_left__478283933907 {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (A : Wq →L[ℂ] Wp) : B.hsInner (0 : Wq →L[ℂ] Wp) A = 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBO».«hsInner_zero_left'» := P2M_Formalism_FourierDecayAlt_P_PBO_hsInner_zero_left__478283933907
