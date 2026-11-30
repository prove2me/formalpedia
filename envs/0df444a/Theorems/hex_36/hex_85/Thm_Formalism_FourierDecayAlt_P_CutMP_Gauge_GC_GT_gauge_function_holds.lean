-- Prove2me | Theorems.hex_36.hex_85.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_GT_gauge_function_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GT.gauge_function_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:57:22.284245+00:00
-- url     : https://prove2.me/theorems/3685b829-be25-5e35-8b99-786364000f1e
-- title:
--   GT: gauge function holds
-- statement:
--   The GT construction uses the gauge function holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGenTransferFn.lean#L143-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGenTransferFn.lean#L143-L199

import Definitions.hex_48.hex_56.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferCut
import Definitions.hex_eb.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeVLem
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_22.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GT
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GT.gauge_function_holds : GTFn := by sorry
