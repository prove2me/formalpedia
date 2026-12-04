-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.dzbQ_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:42:23.626937+00:00
-- url     : https://prove2.me/submissions/a7cefe98-9bf7-43e8-a9ed-acdeb2dad133

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_61.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeB
import Theorems.hex_e1.hex_65.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_ev_inv__351291cc1b5a
import Theorems.hex_dc.hex_ad.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_coordQ_unit
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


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
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution (hTT : 0 ≤ P.TT) (f : SmQ P.r P.TT) (q : Qp P.r P.TT) :
    ((dzbQ P f : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q = wirt M.vzb (MA.ext (f : Qp P.r P.TT → ℂ)) q.1 := by
  show ((Ring.inverse (coordQ M.vzb : SmQ P.r P.TT) : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q *
      (MA.coordE M.vzb q.1 * wirt M.vzb (MA.ext (f : Qp P.r P.TT → ℂ)) q.1) = _
  rw [ev_inv' P _ (coordQ_unit P hTT M.vzb) q]
  have hz : q.1.2 ≠ 0 := by
    intro h0
    have h2 := q.2.2
    rw [h0, Complex.normSq_zero] at h2
    linarith
  have hne : MA.coordE M.vzb q.1 ≠ 0 := by
    have h1 : MA.coordE M.vzb q.1 = (starRingEnd ℂ) q.1.2 := by
      simp [MA.coordE, MA.zE, M.vzb]
    rw [h1]
    exact (map_ne_zero _).mpr hz
  rw [show ((coordQ M.vzb : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q = MA.coordE M.vzb q.1 from rfl,
    ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
