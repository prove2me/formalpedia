-- Prove2me | solution 1 for Formalism.IndefR.Eqv.KerDiag.bumpQ_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:20:16.831467+00:00
-- url     : https://prove2.me/submissions/8572bbb9-edac-491f-b6fa-0fe9901310c2

import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
import Theorems.hex_71.hex_89.Thm_Formalism_IndefR_Eqv_KerDiag_contDiff_qdist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Metric Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace Formalism.IndefR.Eqv.KerDiag
theorem _root_.solution (r : ℝ) : ContDiff ℝ ∞ (bumpQ (n := n) r) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_qdist.div_const _))
end Formalism.IndefR.Eqv.KerDiag
