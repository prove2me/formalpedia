-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.continuous_expLie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:18:41.221566+00:00
-- url     : https://prove2.me/submissions/4e8f9608-975f-4f00-8c37-e511ca3b1a27

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_d3.hex_b0.Thm_P2M_Formalism_MainNotions_BridgeCSB_continuous_unrealify__39f9a65fd8bf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
open MeasureTheory.Measure
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution (S : Set (Mat k r)) :
    Continuous fun x : lieE S => (fun i j => NormedSpace.exp (unrealify (x : EuclideanSpace ℝ _)) i j : Mt k r) := by
  have h2 : Continuous fun M : Mat k r => NormedSpace.exp M := NormedSpace.exp_continuous
  exact h2.comp ((continuous_unrealify' _).comp continuous_subtype_val)
end Formalism.MainNotions.BridgeCSB
