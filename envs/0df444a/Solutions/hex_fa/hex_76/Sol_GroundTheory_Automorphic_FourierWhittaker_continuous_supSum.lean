-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.continuous_supSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T23:08:38.88317+00:00
-- url     : https://prove2.me/submissions/e542aafb-a70c-4ced-a759-8368d9fc25b5

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffBlockGLEqOfVecMulEq
import Definitions.hex_a8.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (m : ℕ) : Continuous (supSum (K := K) (n := n) m) :=
  continuous_finsetSum _ fun p _ => continuous_apply p
end GroundTheory.Automorphic.FourierWhittaker
