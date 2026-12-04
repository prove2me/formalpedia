-- Prove2me | Theorems.hex_39.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutSE_isOpen_ne_zero_complex
-- name    : Formalism.FourierDecayAlt.P.CutSE.isOpen_ne_zero_complex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:20:22.91762+00:00
-- url     : https://prove2.me/theorems/39a360b5-0d3e-58c7-9a15-621c96160f81
-- title:
--   Cut SE: is Open ne zero complex
-- statement:
--   The Cut SE construction uses the is Open ne zero complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpansionSiteZeroInduction.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpansionSiteZeroInduction.lean#L15-L15

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_01.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpansionSiteZeroInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD

theorem Formalism.FourierDecayAlt.P.CutSE.isOpen_ne_zero_complex : IsOpen {t : ℂ | t ≠ 0} := by sorry
