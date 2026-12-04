-- Prove2me | solution 1 for GroundTheory.ProfCoh.cochainsMapAlong_cupPairingCochains
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:30:00.64435+00:00
-- url     : https://prove2.me/submissions/2cc779b3-b87a-4665-9c3b-373f5cadcae6

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_55.hex_a2.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransport
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_1e.hex_0c.Thm_GroundTheory_ProfCoh_partialProd_comp_monoidHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
noncomputable section
variable {k G G' : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] {ι ι' : Type u} {H : ι → Type u}
  {H' : ι' → Type u} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
  [∀ j, Group (H' j)] [∀ j, TopologicalSpace (H' j)] [∀ j, IsTopologicalGroup (H' j)]
  (φ : ∀ i, H i →ₜ* G) (φ' : ∀ j, H' j →ₜ* G') (θ : G ≃ₜ* G') (e : ι ≃ ι') (ψ : ∀ i, H i ≃ₜ* H' (e i))
  (hcomm : ∀ i h, θ (φ i h) = φ' (e i) (ψ i h))
variable {K₁ K₂ : Type u} [Group K₁] [TopologicalSpace K₁] [IsTopologicalGroup K₁] [Group K₂]
  [TopologicalSpace K₂] [IsTopologicalGroup K₂] (ι₀ : K₁ →* K₂) (hι₀ : Continuous ι₀)
  {A B C : Rep.{u} k K₂} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  {A₁ B₁ C₁ : Rep.{u} k K₁} [IsDiscreteRep A₁] [IsDiscreteRep B₁] [IsDiscreteRep C₁]
  (a : Rep.res ι₀ A ⟶ A₁) (b : Rep.res ι₀ B ⟶ B₁) (c : Rep.res ι₀ C ⟶ C₁) (μ : A ⊗ B ⟶ C)
  (μ₁ : A₁ ⊗ B₁ ⟶ C₁) (hμ : (Rep.resFunctor ι₀).map μ ≫ c = resTensorHom ι₀ a b ≫ μ₁)
include hμ
namespace GroundTheory.ProfCoh
theorem _root_.solution {r s n : ℕ} (h : r + s = n) (x : (cochainsComplex A).X r)
    (z : (cochainsComplex B).X s) :
    ((cochainsMapAlong ι₀ hι₀ c).f n).hom (cupPairingCochains μ h x z) =
      cupPairingCochains μ₁ h (((cochainsMapAlong ι₀ hι₀ a).f r).hom x)
        (((cochainsMapAlong ι₀ hι₀ b).f s).hom z) := by
  apply cochainOf_injective
  funext σ
  change c.hom (μ.hom (cupCochain h (cochainOf A x) (cochainOf B z) (⇑ι₀ ∘ σ))) =
    μ₁.hom (cupCochain h (fun τ => a.hom (cochainOf A x (⇑ι₀ ∘ τ)))
      (fun τ => b.hom (cochainOf B z (⇑ι₀ ∘ τ))) σ)
  rw [cupCochain_apply, cupCochain_apply, ← Rep.hom_comm_apply, partialProd_comp_monoidHom]
  exact congrArg (fun F : Rep.res ι₀ (A ⊗ B) ⟶ C₁ => F.hom
    ((cochainOf A x fun i => (⇑ι₀ ∘ σ) ⟨i, by omega⟩) ⊗ₜ[k]
      B.ρ (ι₀ (Fin.partialProd σ ⟨r, by omega⟩))
        (cochainOf B z fun j => (⇑ι₀ ∘ σ) ⟨r + j, by omega⟩) :
      (A ⊗ B : Rep k K₂))) hμ
end GroundTheory.ProfCoh
