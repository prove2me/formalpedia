-- Prove2me | solution 1 for PI.AmpOrbQuot.measurable_nInv_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:12:36.406487+00:00
-- url     : https://prove2.me/submissions/ac0637fe-e01e-464f-9d7a-1bc1d8f6fbf6

import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
import Theorems.hex_cb.hex_61.Thm_PI_AmpOrbQuot_measurable_nInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology Set
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
variable (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (μR : Measure (Mt k r)) (K : ℕ → Set (Mt k r))
variable {g μR K}
namespace PI.AmpOrbQuot
theorem _root_.solution (y : PairSp k r) : Measurable (fun a : Mt k r => nInv g a y) := by
  have hm : Measurable (fun a : Mt k r => (a, y)) := by
    first
      | exact measurable_prodMk_right
      | exact measurable_prod_mk_right
      | fun_prop
  have e : (fun a : Mt k r => nInv g a y) = (fun p : Mt k r × PairSp k r => nInv g p.1 p.2) ∘ (fun a => (a, y)) := rfl
  rw [e]
  exact (measurable_nInv g).comp hm
end PI.AmpOrbQuot
