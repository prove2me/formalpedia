-- Prove2me | solution 1 for PI.AmpOrbQuot.measurable_stabAct_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:48:43.908835+00:00
-- url     : https://prove2.me/submissions/7ad3d32c-31ee-4306-926b-379b9434ab94

import Definitions.hex_fa.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfUh
import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
namespace PI.AmpOrbQuot
theorem _root_.solution (g a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    Measurable (stabAct (k := k) (r := r) g a) := by
  have hof : Continuous (fun x : Mt k r => Matrix.of x) := continuous_id
  have hc : Continuous (stabAct (k := k) (r := r) g a) := by
    unfold stabAct
    first
      | fun_prop
      | continuity
  exact hc.measurable
end PI.AmpOrbQuot
