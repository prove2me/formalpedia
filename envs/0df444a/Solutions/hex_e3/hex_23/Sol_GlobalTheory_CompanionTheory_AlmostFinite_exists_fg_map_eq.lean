-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlmostFinite.exists_fg_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:38:43.802786+00:00
-- url     : https://prove2.me/submissions/73ff6200-daed-4fb4-b0b3-80e1e4e7cc75

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_35.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFinitelyGeneratedSerreClass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlmostFinite
variable {R : Type} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
namespace GlobalTheory.CompanionTheory.AlmostFinite
theorem _root_.solution {M₂ : Type*} [AddCommGroup M₂] [Module R M₂] (g : M →ₗ[R] M₂)
    {G : Submodule R M₂} (hG : G.FG) (hle : G ≤ LinearMap.range g) :
    ∃ G' : Submodule R M, G'.FG ∧ G'.map g = G := by
  classical
  obtain ⟨s, rfl⟩ := hG
  have h : (s : Set M₂) ⊆ g '' Set.univ := fun y hy => by
    simpa using hle (Submodule.subset_span hy)
  obtain ⟨s', -, rfl⟩ := Finset.subset_set_image_iff.1 h
  exact ⟨Submodule.span R (s' : Set M), ⟨s', rfl⟩, by rw [Submodule.map_span]; simp⟩
end GlobalTheory.CompanionTheory.AlmostFinite
