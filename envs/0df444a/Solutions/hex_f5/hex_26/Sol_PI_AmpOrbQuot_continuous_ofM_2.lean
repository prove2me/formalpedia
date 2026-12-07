-- Prove2me | solution 2 for PI.AmpOrbQuot.continuous_ofM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:55:45.166557+00:00
-- url     : https://prove2.me/submissions/9cf25eda-a8d2-42bd-bc14-7d5a1a7858a4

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
theorem solution {X : Type*} [TopologicalSpace X] {f : X → Mt k r} (hf : Continuous f) :
    Continuous (fun x => Matrix.of (f x)) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
