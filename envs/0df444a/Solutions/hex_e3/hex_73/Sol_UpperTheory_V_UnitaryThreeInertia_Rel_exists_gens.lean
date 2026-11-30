-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Rel.exists_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:36:27.642271+00:00
-- url     : https://prove2.me/submissions/43fd80fd-6d94-4909-9679-8fe1be51b282

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
import Theorems.hex_b1.hex_68.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_exists_gens_wt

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
variable {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] [IsCO O A]
  (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜]
namespace UpperTheory.V.UnitaryThreeInertia.Rel
theorem _root_.solution [Finite A] [Finite (ResidueField O)] {J : Ideal A} (hJ : J.IsHomogeneous 𝒜) (n : ℤ → ℕ)
    (hc : ∀ j, Nat.card (J.map (Ideal.Quotient.mk (Kj 𝒜 J j))) ≤ Nat.card (ResidueField O) ^ n j) :
    ∃ f : (j : ℤ) → Fin (n j) → A, (∀ j i, f j i ∈ J ∧ f j i ∈ 𝒜 j) ∧
      J ≤ Ideal.span (⋃ j, Set.range (f j)) ⊔ maximalIdeal A * J := by
  classical
  choose f hf hf' using fun j => exists_gens_wt 𝒜 hJ j (n j) (hc j)
  refine ⟨f, hf, fun x hx => ?_⟩
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  exact Ideal.sum_mem _ fun j _ =>
    sup_le_sup_right (Ideal.span_mono (Set.subset_iUnion (fun j => Set.range (f j)) j)) _ (hf' j x hx)
end UpperTheory.V.UnitaryThreeInertia.Rel
