-- Prove2me | Theorems.hex_20.hex_b0.Thm_Formalism_FourierDecayAlt_P_PBQ_upper_inj
-- name    : Formalism.FourierDecayAlt.P.PBQ.upper_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:57:13.946162+00:00
-- url     : https://prove2.me/theorems/20b023f1-5e2d-5281-9e13-fef341a2dfbd
-- title:
--   PBQ: upper inj
-- statement:
--   The PBQ construction uses the upper inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMkTopKr.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMkTopKr.lean#L19-L24

import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_42.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTopKr
import Theorems.hex_4c.hex_b3.Thm_Formalism_FourierDecayAlt_P_Ux2_upper_inj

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.PBQ.upper_inj {p : ℕ} {u u' : G.UT p → ℂ} (h : G.upper u = G.upper u') : u = u' := by sorry
