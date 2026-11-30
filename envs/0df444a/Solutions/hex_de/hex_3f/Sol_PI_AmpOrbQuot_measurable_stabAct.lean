-- Prove2me | solution 1 for PI.AmpOrbQuot.measurable_stabAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:44:52.203536+00:00
-- url     : https://prove2.me/submissions/0a7bc517-58a9-4889-ae34-ca5f364d4f75

import Definitions.hex_fa.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfUh
import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Theorems.hex_ae.hex_aa.Thm_PI_AmpOrbQuot_continuous_stabAct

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
theorem _root_.solution (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    Measurable (fun p : Mt k r × PairSp k r => stabAct g (Matrix.of p.1) p.2) := (continuous_stabAct g).measurable
end PI.AmpOrbQuot
