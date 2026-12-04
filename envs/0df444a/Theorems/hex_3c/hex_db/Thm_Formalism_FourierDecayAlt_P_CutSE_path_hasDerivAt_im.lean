-- Prove2me | Theorems.hex_3c.hex_db.Thm_Formalism_FourierDecayAlt_P_CutSE_path_hasDerivAt_im
-- name    : Formalism.FourierDecayAlt.P.CutSE.path_hasDerivAt_im
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:01:11.416098+00:00
-- url     : https://prove2.me/theorems/3cdb2bee-dac7-52c2-9e74-e3ad91e17854
-- title:
--   Cut SE: path has Deriv At im
-- statement:
--   The Cut SE construction uses the path has Deriv At im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralSobolevSecondOrder.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralSobolevSecondOrder.lean#L89-L91

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_25.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralSobolevSecondOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE

theorem Formalism.FourierDecayAlt.P.CutSE.path_hasDerivAt_im (x v : ℝ) :
    HasDerivAt (fun w : ℝ => (x : ℂ) + (w : ℂ) * Complex.I) Complex.I v := by sorry
