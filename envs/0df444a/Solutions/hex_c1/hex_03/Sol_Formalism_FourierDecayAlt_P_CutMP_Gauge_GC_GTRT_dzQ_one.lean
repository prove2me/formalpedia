-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRT.dzQ_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T03:59:44.967948+00:00
-- url     : https://prove2.me/submissions/9a5a6b56-cd6b-4370-a9f7-408770104ab3

import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Definitions.hex_e8.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRTrans
import Theorems.hex_9e.hex_88.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvTr_dzQ_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRT
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem solution (P : M.Par) (hTT : 0 ≤ P.TT) : dzQ P (1 : MA.SmQ P.r P.TT) = 0 := by
  exact Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvTr.dzQ_one (P) (hTT)
