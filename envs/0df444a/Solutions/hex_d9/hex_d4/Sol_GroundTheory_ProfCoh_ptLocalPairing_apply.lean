-- Prove2me | solution 1 for GroundTheory.ProfCoh.ptLocalPairing_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:46.828648+00:00
-- url     : https://prove2.me/submissions/c75630bd-bd0f-4e27-b18d-3d1ca8dd533f

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
  (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
variable (inv : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ QZ)
namespace GroundTheory.ProfCoh
theorem _root_.solution (v : ι) {r s : ℕ} (h : r + s = 2)
    (ξ : cohomology (Rep.res (φ v).toMonoidHom M) r)
    (η : cohomology (Rep.res (φ v).toMonoidHom (dualRep D M)) s) :
    ptLocalPairing φ D M inv v h ξ η = inv v (cupPairing (ptLocalEval φ D M v) h ξ η) :=
  rfl
end GroundTheory.ProfCoh
