-- Prove2me | solution 1 for GroundTheory.ProfCoh.compactCup_compactCohomologyMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:37.706668+00:00
-- url     : https://prove2.me/submissions/870075b0-1734-4b0c-ac20-c1c6f5d8f89c

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_30.hex_80.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseCupNat
import Theorems.hex_13.hex_b6.Thm_GroundTheory_ProfCoh_LeibnizPairing_homology_homologyMap
import Theorems.hex_9a.hex_b6.Thm_P2M_GroundTheory_ProfCoh_cupCochain_tensorHom_eq__ec619f25ac29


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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {A A' B C C' : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep A'] [IsDiscreteRep B] [IsDiscreteRep C]
  [IsDiscreteRep C'] {Aᵥ A'ᵥ Cᵥ C'ᵥ : ∀ v, Rep.{u} k (H v)} [∀ v, IsDiscreteRep (Aᵥ v)]
  [∀ v, IsDiscreteRep (A'ᵥ v)] [∀ v, IsDiscreteRep (Cᵥ v)] [∀ v, IsDiscreteRep (C'ᵥ v)]
  {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v} {a' : ∀ v, Rep.res (φ v).toMonoidHom A' ⟶ A'ᵥ v}
  {c : ∀ v, Rep.res (φ v).toMonoidHom C ⟶ Cᵥ v} {c' : ∀ v, Rep.res (φ v).toMonoidHom C' ⟶ C'ᵥ v}
namespace GroundTheory.ProfCoh
theorem _root_.solution (g : A ⟶ A') (gᵥ : ∀ v, Aᵥ v ⟶ A'ᵥ v)
    (hg : ∀ v, a v ≫ gᵥ v = (Rep.resFunctor (φ v).toMonoidHom).map g ≫ a' v)
    (μ' : A' ⊗ B ⟶ C) (μ'ᵥ : ∀ v, A'ᵥ v ⊗ Rep.res (φ v).toMonoidHom B ⟶ Cᵥ v)
    (hμ' : ∀ v, (Rep.resFunctor (φ v).toMonoidHom).map μ' ≫ c v =
      resTensorHom (φ v).toMonoidHom (a' v) (𝟙 _) ≫ μ'ᵥ v)
    (hμ : ∀ v, (Rep.resFunctor (φ v).toMonoidHom).map ((g ⊗ₘ 𝟙 B) ≫ μ') ≫ c v =
      resTensorHom (φ v).toMonoidHom (a v) (𝟙 _) ≫ ((gᵥ v ⊗ₘ 𝟙 _) ≫ μ'ᵥ v))
    {r s n : ℕ} (h : r + s = n) (x : compactCohomology φ A Aᵥ a r) (y : cohomology B s) :
    compactCup φ μ' μ'ᵥ hμ' h ((compactCohomologyMap φ g gᵥ hg r).hom x) y =
      compactCup φ ((g ⊗ₘ 𝟙 B) ≫ μ') (fun v => (gᵥ v ⊗ₘ 𝟙 _) ≫ μ'ᵥ v) hμ h x y := by
  have e := LeibnizPairing.homology_homologyMap
    (compactCupLeibniz φ ((g ⊗ₘ 𝟙 B) ≫ μ') (fun v => (gᵥ v ⊗ₘ 𝟙 _) ≫ μ'ᵥ v) hμ)
    (compactCupLeibniz φ μ' μ'ᵥ hμ') (compactCochainsMap φ g gᵥ hg) (𝟙 (cochainsComplex B)) ?_ h x y
  · rw [HomologicalComplex.homologyMap_id] at e
    exact e.symm
  intro r s n h p z
  revert p
  intro (p : (cochainsComplex A).X r × shiftNegOneX (piComplex fun v => cochainsComplex (Aᵥ v)) r)
  obtain ⟨x0, b⟩ := p
  refine Prod.ext ?_ ?_
  · apply cochainOf_injective
    funext σ
    exact cupCochain_tensorHom_eq' ((g ⊗ₘ 𝟙 B) ≫ μ') μ' g rfl h (cochainOf _ x0) (cochainOf _ z) σ
  · cases r with
    | zero => rfl
    | succ r =>
      cases n with
      | zero => rfl
      | succ m =>
        revert b
        intro (b : (piComplex fun v => cochainsComplex (Aᵥ v)).X r)
        refine funext fun v => ?_
        apply cochainOf_injective
        funext σ
        exact cupCochain_tensorHom_eq' ((gᵥ v ⊗ₘ 𝟙 _) ≫ μ'ᵥ v) (μ'ᵥ v) (gᵥ v) rfl (show r + s = m by omega)
          (cochainOf _ (b v)) (fun τ => cochainOf B z (⇑(φ v).toMonoidHom ∘ τ)) σ
end GroundTheory.ProfCoh
