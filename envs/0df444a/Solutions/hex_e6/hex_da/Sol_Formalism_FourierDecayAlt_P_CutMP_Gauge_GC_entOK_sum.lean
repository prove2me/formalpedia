-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:57:22.836665+00:00
-- url     : https://prove2.me/submissions/734460c6-55cd-480d-86c6-8d20747bcd38

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
import Theorems.hex_81.hex_38.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_zero
import Theorems.hex_92.hex_62.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_add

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
theorem _root_.solution {ι : Type} (s : Finset ι) (A : ι → MA.A P (MA.DQ P)) (hA : ∀ i ∈ s, EntOK P (A i)) :
    EntOK P (∑ i ∈ s, A i) := by
  classical
  revert hA
  refine Finset.induction_on s (fun _ => by rw [Finset.sum_empty]; exact fun _ _ => locOp_zero) ?_
  intro i s hi ih hA
  rw [Finset.sum_insert hi]
  exact entOK_add P (hA i (Finset.mem_insert_self i s)) (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
