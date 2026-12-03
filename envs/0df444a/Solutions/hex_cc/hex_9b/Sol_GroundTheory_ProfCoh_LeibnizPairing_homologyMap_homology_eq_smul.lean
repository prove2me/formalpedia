-- Prove2me | solution 1 for GroundTheory.ProfCoh.LeibnizPairing.homologyMap_homology_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T00:45:36.844154+00:00
-- url     : https://prove2.me/submissions/b6cab9b8-322e-408f-bd71-42cbf435e286

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k : Type u} [CommRing k] {M N P M' N' : CochainComplex (ModuleCat.{u} k) ℕ}
namespace GroundTheory.ProfCoh
namespace LeibnizPairing
theorem _root_.solution (μ₁ : LeibnizPairing M N P)
    (μ₂ : LeibnizPairing N' M' P) (F : P ⟶ P) (G : N ⟶ N') (H : M ⟶ M') (c : ℕ → ℕ → k)
    (hF : ∀ {r s n : ℕ} (h : r + s = n) (h' : s + r = n) (x : M.X r) (y : N.X s),
      (F.f n).hom (μ₁.μ h x y) = c r s • μ₂.μ h' ((G.f s).hom y) ((H.f r).hom x))
    {r s n : ℕ} (h : r + s = n) (h' : s + r = n) (x : M.homology r) (y : N.homology s) :
    (HomologicalComplex.homologyMap F n).hom (μ₁.homology h x y) =
      c r s • μ₂.homology h' ((HomologicalComplex.homologyMap G s).hom y)
        ((HomologicalComplex.homologyMap H r).hom x) := by
  obtain ⟨x, rfl⟩ := homologyπ_hom_surjective M r x
  obtain ⟨y, rfl⟩ := homologyπ_hom_surjective N s y
  rw [homologyMap_homologyπ_apply, homologyMap_homologyπ_apply, LeibnizPairing.homology_homologyπ,
    LeibnizPairing.homology_homologyπ, homologyMap_homologyπ_apply, ← map_smul]
  congr 1
  apply iCycles_hom_injective
  rw [iCycles_cyclesMap_apply, LeibnizPairing.iCycles_cycles, map_smul, LeibnizPairing.iCycles_cycles,
    iCycles_cyclesMap_apply, iCycles_cyclesMap_apply]
  exact hF h h' _ _
end LeibnizPairing
end GroundTheory.ProfCoh
