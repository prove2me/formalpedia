-- Prove2me | solution 1 for GroundTheory.ProfCoh.LeibnizPairing.homologyMap_homology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:39:32.571486+00:00
-- url     : https://prove2.me/submissions/1ce12d47-c8ed-4087-a1c3-5d72d5c493ac

import Mathlib
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Theorems.hex_47.hex_85.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7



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
namespace GroundTheory.ProfCoh
namespace LeibnizPairing
theorem _root_.solution {M N P P' : CochainComplex (ModuleCat.{u} k) ℕ}
    (μ₁ : LeibnizPairing M N P) (μ₂ : LeibnizPairing M N P') (ψ : P ⟶ P')
    (hψ : ∀ {r s n : ℕ} (h : r + s = n) (x : M.X r) (y : N.X s),
      (ψ.f n).hom (μ₁.μ h x y) = μ₂.μ h x y)
    {r s n : ℕ} (h : r + s = n) (x : M.homology r) (y : N.homology s) :
    (HomologicalComplex.homologyMap ψ n).hom (μ₁.homology h x y) = μ₂.homology h x y := by
  obtain ⟨x, rfl⟩ := homologyπ_hom_surjective M r x
  obtain ⟨y, rfl⟩ := homologyπ_hom_surjective N s y
  rw [LeibnizPairing.homology_homologyπ, homologyMap_homologyπ_apply,
    LeibnizPairing.homology_homologyπ]
  congr 1
  apply iCycles_hom_injective
  rw [iCycles_cyclesMap_apply, LeibnizPairing.iCycles_cycles, LeibnizPairing.iCycles_cycles]
  exact hψ h _ _
end LeibnizPairing
end GroundTheory.ProfCoh
