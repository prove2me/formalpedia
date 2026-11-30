-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Four.Alg.isSemisimpleRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:07:25.76373+00:00
-- url     : https://prove2.me/submissions/56714e91-6dee-4cdf-8324-aa3e12ac052d

import Definitions.hex_28.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_CompP
import Definitions.hex_28.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_IsSemisimpleRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four PositivityTheory.RgUd.T.Nil.Four.Alg
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four
variable {k : Type} [Field k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Nil.Four.Alg
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z) : IsSemisimpleRing Z := by
  letI := zComm Z hZ
  haveI : IsReduced Z := hZ.2
  haveI : IsArtinianRing Z := IsArtinianRing.of_finite k Z
  exact IsArtinianRing.isSemisimpleRing_of_isReduced Z
end PositivityTheory.RgUd.T.Nil.Four.Alg
