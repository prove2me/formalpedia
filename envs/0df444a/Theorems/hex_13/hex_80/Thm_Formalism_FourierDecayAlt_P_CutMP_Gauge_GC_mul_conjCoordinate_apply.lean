-- Prove2me | Theorems.hex_13.hex_80.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_mul_conjCoordinate_apply
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.mul_conjCoordinate_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:22.641157+00:00
-- url     : https://prove2.me/theorems/1380ba1d-72d4-57f7-b7c7-33925ae36cd9
-- title:
--   GC: mul conj Coordinate apply
-- statement:
--   The GC construction uses the mul conj Coordinate apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnGaugeB.lean#L206-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnGaugeB.lean#L206-L212

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_61.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.mul_conjCoordinate_apply (f : SmQ P.r P.TT) (q : Qp P.r P.TT) :
    ((show SmQ P.r P.TT from ((MA.DQ P).zbP).1 f) : Qp P.r P.TT → ℂ) q = star q.1.2 * (f : Qp P.r P.TT → ℂ) q := by sorry
