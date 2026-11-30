-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Four.continuous_qZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:57:09.690074+00:00
-- url     : https://prove2.me/submissions/d4f5fefe-6130-4957-b41a-730648076e40

import Definitions.hex_0d.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseP
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_83.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_ContinuousQZ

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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ}
namespace PositivityTheory.RgUd.T.Nil.Four
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) :
    Continuous (qZ Z : Matrix (Fin n) (Fin n) k → _) := by
  unfold qZ
  exact continuous_pi fun i => (continuous_const.matrix_mul continuous_id).matrix_trace
end PositivityTheory.RgUd.T.Nil.Four
