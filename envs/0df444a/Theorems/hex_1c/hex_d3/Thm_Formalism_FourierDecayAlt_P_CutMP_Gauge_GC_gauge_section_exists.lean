-- Prove2me | Theorems.hex_1c.hex_d3.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gauge_section_exists
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gauge_section_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T06:24:55.908907+00:00
-- url     : https://prove2.me/theorems/1cd3d9fc-895b-5a60-8327-b62cf421b11f
-- title:
--   GC: gauge section exists
-- statement:
--   The GC construction uses the gauge section exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TheSectionStab.lean#L353-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TheSectionStab.lean#L353-L356

import Definitions.hex_85.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheSection
import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_24.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheSectionStab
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gauge_section_exists : SecExists := by sorry
