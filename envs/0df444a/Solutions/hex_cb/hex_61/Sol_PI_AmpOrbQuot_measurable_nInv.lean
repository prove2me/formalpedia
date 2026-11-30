-- Prove2me | solution 1 for PI.AmpOrbQuot.measurable_nInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:03:25.155446+00:00
-- url     : https://prove2.me/submissions/ce2160c5-c218-4f26-b605-b2515c8e58e1

import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
import Theorems.hex_9d.hex_a7.Thm_PI_AmpOrbQuot_measurable_stabAct_inv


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
namespace PI.AmpOrbQuot
theorem _root_.solution : Measurable (fun p : Mt k r × PairSp k r => nInv g p.1 p.2) := (measurable_stabAct_inv g).fst.snd
end PI.AmpOrbQuot
