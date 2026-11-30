-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.locOp_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:39:03.680884+00:00
-- url     : https://prove2.me/submissions/840adc1d-7b8d-4bcd-92e8-faed3b715c3b

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
import Theorems.hex_e1.hex_29.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_add
import Theorems.hex_81.hex_38.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_zero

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
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution {ι : Type} (s : Finset ι) (T : ι → Module.End ℂ (MA.SmQ r TT)) (hT : ∀ i ∈ s, LocOpQ (T i)) :
    LocOpQ (∑ i ∈ s, T i) := by
  classical
  revert hT
  refine Finset.induction_on s (fun _ => by simpa using locOp_zero) ?_
  intro i s hi ih hT
  rw [Finset.sum_insert hi]
  exact locOp_add (hT i (Finset.mem_insert_self i s)) (ih fun j hj => hT j (Finset.mem_insert_of_mem hj))
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
