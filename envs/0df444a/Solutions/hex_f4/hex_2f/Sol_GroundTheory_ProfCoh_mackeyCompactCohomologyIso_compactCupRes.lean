-- Prove2me | solution 1 for GroundTheory.ProfCoh.mackeyCompactCohomologyIso_compactCupRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:52:30.823111+00:00
-- url     : https://prove2.me/submissions/191c49aa-df78-4266-ae50-92ff694c7e3b

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Theorems.hex_00.hex_bb.Thm_GroundTheory_ProfCoh_shapiroCochains_cupPairingCochains
import Theorems.hex_a6.hex_be.Thm_GroundTheory_ProfCoh_mackeyLocalMap_pi_cup
import Theorems.hex_db.hex_ac.Thm_GroundTheory_ProfCoh_mackeyLocalHomotopy_cup
import Theorems.hex_67.hex_f5.Thm_GroundTheory_ProfCoh_mackeyLocalHomotopy_cup_zero_left
import Theorems.hex_50.hex_4c.Thm_GroundTheory_ProfCoh_mackeyLocalHomotopy_cup_zero_right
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
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)]
  [∀ v, TopologicalSpace (Hv v)] [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)]
  (V : OpenSubgroup G) (φ : ∀ v, Hv v →ₜ* G)
variable {N₁ N₂ N₃ : Rep.{u} k (V : Subgroup G)} [IsDiscreteRep N₁] [IsDiscreteRep N₂]
  [IsDiscreteRep N₃] (μ : N₁ ⊗ N₂ ⟶ N₃)
namespace GroundTheory.ProfCoh
theorem _root_.solution {r s n : ℕ} (h : r + s = n)
    (y : compactCohomologyRes φ (Rep.coind (V : Subgroup G).subtype N₁) r)
    (x : cohomology (Rep.coind (V : Subgroup G).subtype N₂) s) :
    (mackeyCompactCohomologyIso V φ N₃ n).hom.hom
        (compactCupRes φ (coindPairing (V : Subgroup G) μ) h y x) =
      compactCupRes (mackeyFamily V φ) μ h ((mackeyCompactCohomologyIso V φ N₁ r).hom.hom y)
        ((shapiroMap V N₂ s).hom x) := by
  have hc := fun {r s n : ℕ} (hh : r + s = n)
      (x₀ : (cochainsComplex (Rep.coind (V : Subgroup G).subtype N₁)).X r)
      (z₀ : (cochainsComplex (Rep.coind (V : Subgroup G).subtype N₂)).X s) =>
    localRes_cupPairingCochains φ (coindPairing (V : Subgroup G) μ)
      (Aᵥ := fun v => Rep.res (φ v).toMonoidHom (Rep.coind (V : Subgroup G).subtype N₁))
      (Bᵥ := fun v => Rep.res (φ v).toMonoidHom (Rep.coind (V : Subgroup G).subtype N₂))
      (Cᵥ := fun v => Rep.res (φ v).toMonoidHom (Rep.coind (V : Subgroup G).subtype N₃))
      (a := fun _ => 𝟙 _) (b := fun _ => 𝟙 _) (c := fun _ => 𝟙 _)
      (fun v => (Rep.resFunctor (φ v).toMonoidHom).map (coindPairing (V : Subgroup G) μ))
      (fun v => resFunctor_map_comp_id (φ v).toMonoidHom _) hh x₀ z₀
  have hc' := fun {r s n : ℕ} (hh : r + s = n) (x₀ : (cochainsComplex N₁).X r)
      (z₀ : (cochainsComplex N₂).X s) =>
    localRes_cupPairingCochains (mackeyFamily V φ) μ
      (Aᵥ := mackeyCoeff V φ N₁) (Bᵥ := mackeyCoeff V φ N₂) (Cᵥ := mackeyCoeff V φ N₃)
      (a := fun _ => 𝟙 _) (b := fun _ => 𝟙 _) (c := fun _ => 𝟙 _)
      (fun p => (Rep.resFunctor (mackeyFamily V φ p).toMonoidHom).map μ)
      (fun p => resFunctor_map_comp_id (mackeyFamily V φ p).toMonoidHom _) hh x₀ z₀
  exact mappingCoconeNat.homologyMap_mapOfHomotopy_coconeLeft (mackeyLocalHomotopy V φ N₁)
    (mackeyLocalHomotopy V φ N₃) (mackeyLocalHomotopy V φ N₂) (coindLocalCup V φ μ)
    (cupLeibniz (coindPairing (V : Subgroup G) μ)) (mackeyLocalCup V φ μ) (cupLeibniz μ) hc hc'
    (shapiroCochains_cupPairingCochains V μ) (mackeyLocalMap_pi_cup V φ μ)
    (mackeyLocalHomotopy_cup V φ μ) (mackeyLocalHomotopy_cup_zero_left V φ μ)
    (mackeyLocalHomotopy_cup_zero_right V φ μ) h y x
end GroundTheory.ProfCoh
