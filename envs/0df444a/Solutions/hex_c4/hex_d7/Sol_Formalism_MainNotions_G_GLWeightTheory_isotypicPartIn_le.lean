-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.isotypicPartIn_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:36:04.455422+00:00
-- url     : https://prove2.me/submissions/d337030a-e782-4ad9-9f66-246e2ed1c6f4

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (W : Submodule K V) (mu : Fin n → ℤ) : isotypicPartIn E W mu ≤ isoSub E mu := by
  apply Submodule.span_mono
  rintro x ⟨u, hu, v, _, hv, rfl⟩
  exact ⟨u, hu, v, hv, rfl⟩
end Formalism.MainNotions.G.GLWeightTheory
