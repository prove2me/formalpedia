-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.locOp_dz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:27:07.00202+00:00
-- url     : https://prove2.me/submissions/d05ac9e5-5aa7-408e-8c25-b1f61274b137

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
import Theorems.hex_7f.hex_da.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_mul
import Theorems.hex_6b.hex_98.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_mulOp
import Theorems.hex_52.hex_c2.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_euler

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : LocOpQ (MA.DQ P).dzP.1 := by
  show LocOpQ ((MA.DQ P).mulOp ((MA.DQ P).inv ((MA.DQ P).x M.vz)) * (MA.DQ P).ev M.vz)
  exact locOp_mul (locOp_mulOp _) (locOp_euler M.vz (by simp [M.vz]))
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
