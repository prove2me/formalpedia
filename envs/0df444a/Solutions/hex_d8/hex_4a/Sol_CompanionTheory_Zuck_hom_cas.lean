-- Prove2me | solution 1 for CompanionTheory.Zuck.hom_cas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:42:20.14976+00:00
-- url     : https://prove2.me/submissions/32a1e554-8829-4e25-a183-2a16f7917007

import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_6e.hex_9d.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_MultOne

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
theorem _root_.solution (hL : HomLie) {X Y : Obj k r} {f : M X →ₗ[ℂ] M Y} (hX : X.1.OK) (hY : Y.1.OK) (hf : IsHom X Y f)
    (x : M X) : f (cas X x) = cas Y (f x) := by
  have h : ∀ Z x, f (L X Z x) = L Y Z (f x) := fun Z x => LinearMap.congr_fun (hL k r X Y f hX hY hf Z) x
  simp only [cas, LinearMap.sum_apply, Module.End.mul_apply, map_sum, h]
end CompanionTheory.Zuck
