-- Prove2me | Theorems.hex_06.hex_a0.Thm_Formalism_FourierDecayAlt_P_PartialBesselWordSmoothness_wordSmooth_of
-- name    : Formalism.FourierDecayAlt.P.PartialBesselWordSmoothness.wordSmooth_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:03:45.163688+00:00
-- url     : https://prove2.me/theorems/06a047f1-1b7b-5548-8156-499cdb1162a2
-- title:
--   Partial Bessel Word Smoothness: word Smooth of
-- statement:
--   The Partial Bessel Word Smoothness construction uses the word Smooth of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordSmoothPartialBesselInduction.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordSmoothPartialBesselInduction.lean#L51-L53

import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Definitions.hex_e3.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHB2
import Definitions.hex_f3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocOfSmoothOnH
import Definitions.hex_79.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordSmoothPartialBesselInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselWordSmoothness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBQ

theorem Formalism.FourierDecayAlt.P.PartialBesselWordSmoothness.wordSmooth_of (hP : ProperDomPH) : CutHB.WordSmooth := by sorry
