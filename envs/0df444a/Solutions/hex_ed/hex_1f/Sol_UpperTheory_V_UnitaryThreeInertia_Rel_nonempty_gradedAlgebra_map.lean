-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Rel.nonempty_gradedAlgebra_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:28:58.988791+00:00
-- url     : https://prove2.me/submissions/e12384bf-88a1-4995-917b-b62b6df457e6

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel
namespace UpperTheory.V.UnitaryThreeInertia.Rel
theorem _root_.solution {O A B : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing B] [Algebra O B]
    (𝒜 : ℤ → Submodule O A) [SetLike.GradedMonoid 𝒜] (e : ℤ → A →ₗ[O] A)
    (h1 : ∀ j, ∀ x ∈ 𝒜 j, e j x = x) (h2 : ∀ i j, i ≠ j → ∀ x ∈ 𝒜 i, e j x = 0) (φ : A →ₐ[O] B)
    (hk : ∀ j x, φ x = 0 → φ (e j x) = 0) (ht : ⨆ j, (𝒜 j).map φ.toLinearMap = ⊤) :
    Nonempty (GradedAlgebra fun j => (𝒜 j).map φ.toLinearMap) := by
  have hi : DirectSum.IsInternal fun j => (𝒜 j).map φ.toLinearMap := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun j => ?_, ht⟩
    rw [Submodule.disjoint_def]
    rintro _ ⟨f, hf, rfl⟩ hx
    have hle : (⨆ i, ⨆ (_ : i ≠ j), (𝒜 i).map φ.toLinearMap) ≤ (LinearMap.ker (e j)).map φ.toLinearMap :=
      iSup₂_le fun i hi => Submodule.map_mono fun x hx => h2 i j hi x hx
    obtain ⟨g, hg, hfg⟩ := hle hx
    have h3 := hk j (f - g) (by rw [map_sub]; exact sub_eq_zero.2 hfg.symm)
    rw [map_sub, h1 j f hf, LinearMap.mem_ker.1 hg, sub_zero] at h3
    exact h3
  haveI : SetLike.GradedMonoid fun j => (𝒜 j).map φ.toLinearMap :=
    { one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one φ⟩
      mul_mem := by
        rintro i j _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨f * g, SetLike.GradedMul.mul_mem hf hg, map_mul φ f g⟩ }
  exact ⟨{ hi.chooseDecomposition with }⟩
end UpperTheory.V.UnitaryThreeInertia.Rel
