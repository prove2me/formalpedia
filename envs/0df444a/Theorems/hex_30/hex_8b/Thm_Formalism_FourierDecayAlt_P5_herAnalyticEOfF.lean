-- Prove2me | Theorems.hex_30.hex_8b.Thm_Formalism_FourierDecayAlt_P5_herAnalyticEOfF
-- name    : Formalism.FourierDecayAlt.P5.herAnalyticEOfF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:49:44.968129+00:00
-- url     : https://prove2.me/theorems/308b6034-0a49-5a7b-9c4e-f78a71ad7ea8
-- title:
--   P5: her Analytic EOf F
-- statement:
--   The P5 construction uses the her Analytic EOf F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SfiniteOfIsHaarOn.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SfiniteOfIsHaarOn.lean#L31-L34

import Definitions.hex_5d.hex_b1.Def_Formalism_HermitianCurvature_CompositeFormulaOfDensities
import Definitions.hex_7f.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSplitAssocMeasurePreserving
import Definitions.hex_cf.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerClassesOfPartsC
import Definitions.hex_b0.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SfiniteOfIsHaarOn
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd

theorem Formalism.FourierDecayAlt.P5.herAnalyticEOfF (hM : TopDensMeasAll) (hF : HerAnalyticFAll) : HerAnalyticEAll := by sorry
