-- Prove2me | Theorems.hex_23.hex_64.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTRTopNF_of_curvPoly
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTRTopNF_of_curvPoly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:32:38.213599+00:00
-- url     : https://prove2.me/theorems/23647896-5a94-587f-a03f-6093bb150148
-- title:
--   GC: g TRTop NF of curv Poly
-- statement:
--   The GC construction uses the g TRTop NF of curv Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvTop.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvTop.lean#L20-L36

import Definitions.hex_e0.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvCut
import Definitions.hex_8f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCTheta
import Definitions.hex_a1.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTRTopNF_of_curvPoly (h : GTCCurvPoly) : GTRTopNF := by sorry
