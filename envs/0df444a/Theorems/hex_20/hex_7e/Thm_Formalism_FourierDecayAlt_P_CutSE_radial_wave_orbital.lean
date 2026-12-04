-- Prove2me | Theorems.hex_20.hex_7e.Thm_Formalism_FourierDecayAlt_P_CutSE_radial_wave_orbital
-- name    : Formalism.FourierDecayAlt.P.CutSE.radial_wave_orbital
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:10:09.062648+00:00
-- url     : https://prove2.me/theorems/207e0089-fd06-5e48-b8be-96e89252999e
-- title:
--   Cut SE: radial wave orbital
-- statement:
--   The Cut SE construction uses the radial wave orbital property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadialWaveOrbital.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadialWaveOrbital.lean#L11-L14

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_a2.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialWaveOrbital
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.CutSE.radial_wave_orbital : RDWaveJ := by sorry
