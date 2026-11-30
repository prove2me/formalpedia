-- Prove2me | solution 1 for PositivityTheory.RgUd.T.LocStepPf.continuous_pZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:23:08.444082+00:00
-- url     : https://prove2.me/submissions/51ed4827-c1c3-4a15-b8ef-53821db2353c

import Definitions.hex_4d.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocStep
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_2b.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocalContinuity_LocalDescentHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.LocStepPf
open PositivityTheory.RgUd.T
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ}
namespace PositivityTheory.RgUd.T.LocStepPf
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) :
    Continuous (pZ Z : Matrix (Fin n) (Fin n) k → _) := by
  refine continuous_pi fun ij => ?_
  show Continuous fun x : Matrix (Fin n) (Fin n) k =>
    trace (((Module.finBasis k Z ij.2 : Z) : Matrix (Fin n) (Fin n) k) * x ^ (ij.1 : ℕ))
  exact (continuous_const.matrix_mul (continuous_pow _)).matrix_trace
end PositivityTheory.RgUd.T.LocStepPf
