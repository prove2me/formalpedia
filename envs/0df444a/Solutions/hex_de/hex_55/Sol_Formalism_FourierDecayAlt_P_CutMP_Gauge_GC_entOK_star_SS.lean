-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_star_SS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:05:27.250835+00:00
-- url     : https://prove2.me/submissions/d75d045c-70a2-4215-a2fa-adb7fc559011

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
import Theorems.hex_81.hex_38.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_zero
import Theorems.hex_6f.hex_d9.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_algebraMap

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
theorem _root_.solution (l : ℕ) : EntOK P (star (MA.SS P (MA.DQ P) l)) := by
  intro π π'
  rw [Matrix.star_apply]
  unfold MA.SS
  simp only [Matrix.of_apply]
  split_ifs
  · rw [← algebraMap_star_comm]; exact locOp_algebraMap P _
  · rw [star_zero]; exact locOp_zero
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
