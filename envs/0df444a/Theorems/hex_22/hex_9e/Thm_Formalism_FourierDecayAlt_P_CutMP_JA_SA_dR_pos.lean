-- Prove2me | Theorems.hex_22.hex_9e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_dR_pos
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.dR_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:53:59.209526+00:00
-- url     : https://prove2.me/theorems/229e451c-707b-5338-b9f2-4ace8dc3f5e3
-- title:
--   SA: d R pos
-- statement:
--   The SA construction uses the d R pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpFundQ.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpFundQ.lean#L16-L18

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_f0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpFundQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
open Formalism.FourierDecayAlt.P.MAx2.Adj
noncomputable section
variable {r : ℕ} {TT : ℝ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.dR_pos {x : E r} (hx : x ∈ Qset r TT) : 0 < dR x := by sorry
