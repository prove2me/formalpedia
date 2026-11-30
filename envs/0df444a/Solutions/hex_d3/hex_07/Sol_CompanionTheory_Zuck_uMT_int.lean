-- Prove2me | solution 1 for CompanionTheory.Zuck.uMT_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:23:33.351171+00:00
-- url     : https://prove2.me/submissions/d90f3ba5-b273-46e5-a1c8-6f2b4edc8b89

import Definitions.hex_6e.hex_9d.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_MultOne
import Definitions.hex_4e.hex_bc.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_AdjFromApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped Kronecker
noncomputable section
open CompanionTheory CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
namespace CompanionTheory.Zuck
theorem _root_.solution (F : FRep k r) (g : Mx k r) : (uM F.ι)ᵀ * ((triv k r).tens F).ρ g = F.ρ g * (uM F.ι)ᵀ := by
  ext d ⟨u, e⟩
  cases u
  simp [Matrix.mul_apply, uM, FRep.tens, triv, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]
end CompanionTheory.Zuck
