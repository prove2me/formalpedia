-- Prove2me | solution 1 for UpperTheory.V.Base.cokerAb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:34:23.272505+00:00
-- url     : https://prove2.me/submissions/8d7acea4-9b0a-4acb-83d0-af624c44e57b

import Definitions.hex_31.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_RestrictionMemInvariantH1
import Definitions.hex_89.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_TransgOpen
import Definitions.hex_db.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_LengthSpanCocycleFinite
import Definitions.hex_94.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_CokerAb
import Theorems.hex_11.hex_6a.Thm_UpperTheory_V_Base_h2Ab
import Theorems.hex_54.hex_0b.Thm_UpperTheory_V_Base_length_H0_quotient_rep_le
import Theorems.hex_2a.hex_a8.Thm_UpperTheory_V_Base_length_restriction_coker_le_H2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal UpperTheory.V.Base
namespace UpperTheory.V.Base
theorem _root_.solution :
    ∀ (R G M : Type) [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M]
      [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [DiscreteTopology M] (ρ : Representation R G M) [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [IsPrincipalIdealRing R], ContAction ρ → (∀ m : M, Module.length R (Submodule.span R {m}) ≠ ⊤) → (∀ g, ∃ c : R, ∀ m, ρ g m = c • m) →
      ∀ (U' U : Subgroup G) [U'.Normal] (h : U' ≤ U), IsClosed (U : Set G) → IsOpen (U'.subgroupOf U : Set U) →
      (∀ a ∈ U, ∀ b ∈ U, a * b * a⁻¹ * b⁻¹ ∈ U') → Module.length R (resCoker ρ h) ≤ (U'.relIndex U : ℕ∞) ^ 2 * Module.length R (H0U ρ U) := by
  intro R G M _ _ _ _ _ _ _ _ _ _ ρ _ _ _ _ hρ hfin hsc U' U _ h hcl ho hab
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 hcl.isCompact
  haveI : Finite (U ⧸ U'.subgroupOf U) := Subgroup.quotient_finite_of_isOpen _ ho
  haveI : DiscreteTopology (U ⧸ U'.subgroupOf U) := QuotientGroup.discreteTopology ho
  refine (length_restriction_coker_le_H2 ρ hρ h ho).trans ((h2Ab R _ _ (quotRep ρ U U') (fun a b => ?_) (fun m => ?_)
    fun g => ?_).trans (mul_le_mul_right (length_H0_quotient_rep_le ρ U' U) _))
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← mul_inv_eq_one, mul_inv_rev, ← mul_assoc, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact hab a a.2 b b.2
  · have e := (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) (Submodule.span R {m})).length_eq
    rw [Submodule.map_span, Set.image_singleton] at e
    rw [e]
    exact hfin _
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨c, hc⟩ := hsc g
    exact ⟨c, fun m => Subtype.ext (hc m)⟩
end UpperTheory.V.Base
