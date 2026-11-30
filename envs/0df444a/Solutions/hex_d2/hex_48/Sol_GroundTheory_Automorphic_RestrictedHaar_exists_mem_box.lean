-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedHaar.exists_mem_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:15:42.605297+00:00
-- url     : https://prove2.me/submissions/12d50cb4-0930-4739-bd6e-3e2475d26a20

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (C : ∀ i, Subgroup (G i))
namespace GroundTheory.Automorphic.RestrictedHaar
theorem _root_.solution (x : Πʳ i, [G i, (C i : Set (G i))]) : ∃ T : Finset ι, x ∈ box C T := by
  have hx : {i | ¬ x i ∈ C i}.Finite := Filter.eventually_cofinite.1 x.2
  refine ⟨hx.toFinset, fun i hi ↦ ?_⟩
  by_contra h
  exact hi (hx.mem_toFinset.2 h)
end GroundTheory.Automorphic.RestrictedHaar
