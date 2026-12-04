-- Prove2me | solution 1 for GroundTheory.ProfCoh.compactTransport_compactCupRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:10:07.739888+00:00
-- url     : https://prove2.me/submissions/470901c6-926e-4a16-a5a6-92d9f0a01311

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_55.hex_a2.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransport
import Theorems.hex_e4.hex_40.Thm_GroundTheory_ProfCoh_homotopy_ofEq_hom_apply
import Theorems.hex_ec.hex_ac.Thm_GroundTheory_ProfCoh_cochainsMapAlong_cupPairingCochains
import Theorems.hex_6c.hex_65.Thm_GroundTheory_ProfCoh_transportLocal_pi_cup
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_13.hex_b3.Thm_GroundTheory_ProfCoh_localRes_cupPairingCochains
import Theorems.hex_a3.hex_fe.Thm_GroundTheory_ProfCoh_mappingCoconeNat_homologyMap_mapOfHomotopy_coconeLeft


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
variable {A' B' C' : Rep.{u} k G'} [IsDiscreteRep A'] [IsDiscreteRep B'] [IsDiscreteRep C']
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  (fA : Rep.res θ.toMulEquiv.toMonoidHom A' ⟶ A) (fB : Rep.res θ.toMulEquiv.toMonoidHom B' ⟶ B)
  (fC : Rep.res θ.toMulEquiv.toMonoidHom C' ⟶ C) (μ' : A' ⊗ B' ⟶ C') (μ : A ⊗ B ⟶ C)
  (hμ : (Rep.resFunctor θ.toMulEquiv.toMonoidHom).map μ' ≫ fC =
    resTensorHom θ.toMulEquiv.toMonoidHom fA fB ≫ μ)
include hμ
namespace GroundTheory.ProfCoh
theorem _root_.solution {r s n : ℕ} (h : r + s = n) (y : compactCohomologyRes φ' A' r)
    (x : cohomology B' s) :
    (compactTransport φ φ' θ e ψ hcomm fC n).hom (compactCupRes φ' μ' h y x) =
      compactCupRes φ μ h ((compactTransport φ φ' θ e ψ hcomm fA r).hom y)
        ((cohomologyMapAlong θ.toMulEquiv.toMonoidHom (p2mBaseTransport_continuous_mulEquiv_toMonoidHom θ) fB s).hom x) := by
  have hc := fun {r s n : ℕ} (hh : r + s = n) (x₀ : (cochainsComplex A').X r)
      (z₀ : (cochainsComplex B').X s) =>
    localRes_cupPairingCochains φ' μ'
      (Aᵥ := fun j => Rep.res (φ' j).toMonoidHom A') (Bᵥ := fun j => Rep.res (φ' j).toMonoidHom B')
      (Cᵥ := fun j => Rep.res (φ' j).toMonoidHom C')
      (a := fun _ => 𝟙 _) (b := fun _ => 𝟙 _) (c := fun _ => 𝟙 _)
      (fun j => (Rep.resFunctor (φ' j).toMonoidHom).map μ')
      (fun j => resFunctor_map_comp_id (φ' j).toMonoidHom _) hh x₀ z₀
  have hc' := fun {r s n : ℕ} (hh : r + s = n) (x₀ : (cochainsComplex A).X r)
      (z₀ : (cochainsComplex B).X s) =>
    localRes_cupPairingCochains φ μ
      (Aᵥ := fun i => Rep.res (φ i).toMonoidHom A) (Bᵥ := fun i => Rep.res (φ i).toMonoidHom B)
      (Cᵥ := fun i => Rep.res (φ i).toMonoidHom C)
      (a := fun _ => 𝟙 _) (b := fun _ => 𝟙 _) (c := fun _ => 𝟙 _)
      (fun i => (Rep.resFunctor (φ i).toMonoidHom).map μ)
      (fun i => resFunctor_map_comp_id (φ i).toMonoidHom _) hh x₀ z₀
  exact mappingCoconeNat.homologyMap_mapOfHomotopy_coconeLeft
    (Homotopy.ofEq (localRes_transportLocal φ φ' θ e ψ hcomm fA))
    (Homotopy.ofEq (localRes_transportLocal φ φ' θ e ψ hcomm fC))
    (Homotopy.ofEq (localRes_transportLocal φ φ' θ e ψ hcomm fB))
    (LeibnizPairing.pi fun j => cupLeibniz (A := Rep.res (φ' j).toMonoidHom A') (B := Rep.res (φ' j).toMonoidHom B')
        (C := Rep.res (φ' j).toMonoidHom C') ((Rep.resFunctor (φ' j).toMonoidHom).map μ'))
    (cupLeibniz μ')
    (LeibnizPairing.pi fun i => cupLeibniz (A := Rep.res (φ i).toMonoidHom A) (B := Rep.res (φ i).toMonoidHom B)
        (C := Rep.res (φ i).toMonoidHom C) ((Rep.resFunctor (φ i).toMonoidHom).map μ))
    (cupLeibniz μ) hc hc'
    (fun hh x₀ z₀ => cochainsMapAlong_cupPairingCochains _ _ fA fB fC μ' μ hμ hh x₀ z₀)
    (fun hh y₀ w₀ => transportLocal_pi_cup φ φ' θ e ψ hcomm fA fB fC μ' μ hμ hh y₀ w₀)
    (fun _ _ _ => by
      rw [homotopy_ofEq_hom_apply, homotopy_ofEq_hom_apply, homotopy_ofEq_hom_apply, LinearMap.map_zero₂,
        map_zero, smul_zero, add_zero])
    (fun _ _ _ => by rw [homotopy_ofEq_hom_apply, homotopy_ofEq_hom_apply, map_zero])
    (fun _ _ _ => by rw [homotopy_ofEq_hom_apply, homotopy_ofEq_hom_apply, LinearMap.map_zero₂]) h y x
end GroundTheory.ProfCoh
