-- Prove2me | solution 1 for GroundTheory.ProfCoh.compactCohomologyResMap_compactCupRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:21:41.868302+00:00
-- url     : https://prove2.me/submissions/614c083a-7dfc-4ad2-827d-03eb2f10f99b

import Mathlib
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Theorems.hex_c6.hex_f0.Thm_GroundTheory_ProfCoh_LeibnizPairing_homologyMap_homology
import Theorems.hex_94.hex_58.Thm_GroundTheory_ProfCoh_compactCupRes_eq_homology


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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable {A B C C' : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  [IsDiscreteRep C']
namespace GroundTheory.ProfCoh
theorem _root_.solution (μ : A ⊗ B ⟶ C) (ψ : C ⟶ C') {r s n : ℕ}
    (h : r + s = n) (y : compactCohomologyRes φ A r) (x : cohomology B s) :
    (compactCohomologyResMap φ ψ n).hom (compactCupRes φ μ h y x) =
      compactCupRes φ (μ ≫ ψ) h y x := by
  rw [compactCupRes_eq_homology, compactCupRes_eq_homology]
  refine LeibnizPairing.homologyMap_homology _ _ _ (fun {r s n} h p z => ?_) h y x
  revert p
  intro (p : (cochainsComplex A).X r ×
    shiftNegOneX (piComplex fun v => cochainsComplex (Rep.res (φ v).toMonoidHom A)) r)
  refine Prod.ext rfl ?_
  cases r with
  | zero =>
    exact map_zero (shiftNegOneMapF (piMap fun v => cochainsMap
      ((Rep.resFunctor (φ v).toMonoidHom).map ψ)) n).hom
  | succ r =>
    cases n with
    | zero => rfl
    | succ n => rfl
end GroundTheory.ProfCoh
