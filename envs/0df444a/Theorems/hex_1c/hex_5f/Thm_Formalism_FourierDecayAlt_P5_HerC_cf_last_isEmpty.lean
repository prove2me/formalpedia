-- Prove2me | Theorems.hex_1c.hex_5f.Thm_Formalism_FourierDecayAlt_P5_HerC_cf_last_isEmpty
-- name    : Formalism.FourierDecayAlt.P5.HerC.cf_last_isEmpty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:03:58.899355+00:00
-- url     : https://prove2.me/theorems/1c5f99bd-700b-59b0-a62e-091d9e7d6961
-- title:
--   Her C: cf last is Empty
-- statement:
--   The Her C construction uses the cf last is Empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrableCfLast.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrableCfLast.lean#L11-L12

import Definitions.hex_0b.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualCptOfOuter
import Definitions.hex_12.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCfLast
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P5.HerC.cf_last_isEmpty (r : ℕ) : IsEmpty {l : Fin r // (Fin.last r).val ≤ l.val} := by sorry
