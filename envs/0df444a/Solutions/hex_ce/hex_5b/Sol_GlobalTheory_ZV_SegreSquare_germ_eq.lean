-- Prove2me | solution 1 for GlobalTheory.ZV.SegreSquare.germ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:26:38.326289+00:00
-- url     : https://prove2.me/submissions/b6ad6b84-c95f-4ab1-995a-61d3f940fd22

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_27.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VampIsoOfSegreCoordinates
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_fc.hex_37.Thm_GlobalTheory_SegreCoord_exists_secCoord
import Theorems.hex_91.hex_95.Thm_GlobalTheory_SegreCoord_gs_stalkMap
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_SegreCoord_loc_of_secCoord
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.ZV GlobalTheory.ZV.SegreSquare
open GlobalTheory.SegreCoord
variable {X Y : Scheme.{0}} {σ τ : Type}
variable {M : LB X} {th : σ → M.Sec} {p q : Y ⟶ X} {M₂ : LB Y} {th₂ : σ × σ → M₂.Sec}
namespace GlobalTheory.ZV.SegreSquare
theorem _root_.solution (hM : M.IsLB)
    (H : ∀ (T : Type) [CommRing T] (x : Sp T ⟶ Y) (v₁ v₂ : σ → T), SecCoord M th (x ≫ p) v₁ → SecCoord M th (x ≫ q) v₂ →
      SecCoord M₂ th₂ x (fun i => v₁ i.1 * v₂ i.2))
    (y : Y) {j k : M.ι} {l : M₂.ι} (hj : p y ∈ M.U j) (hk : q y ∈ M.U k) (hl : y ∈ M₂.U l) :
    ∃ u : (Y.presheaf.stalk y)ˣ, ∀ i : σ × σ,
      gs p y _ ((th i.1).f j) * gs q y _ ((th i.2).f k) = u * gs (𝟙 Y) y _ ((th₂ i).f l) := by
  obtain ⟨W, hW, hy, hle⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (U := p ⁻¹ᵁ M.U j ⊓ q ⁻¹ᵁ M.U k) (x := y) ⟨hj, hk⟩
  let x : Sp Γ(Y, W) ⟶ Y := hW.fromSpec
  have hx : IsOpenImmersion x := inferInstanceAs (IsOpenImmersion hW.fromSpec)
  have hr : Set.range x = W := hW.range_fromSpec
  obtain ⟨z, rfl⟩ : y ∈ Set.range x := hr ▸ hy
  have hin : ∀ z, x z ∈ W := fun z => hr.le ⟨z, rfl⟩
  obtain ⟨v₁, h₁⟩ := exists_secCoord (th := th) (x := x ≫ p) hM (k := j) fun z => (hle (hin z)).1
  obtain ⟨v₂, h₂⟩ := exists_secCoord (th := th) (x := x ≫ q) hM (k := k) fun z => (hle (hin z)).2
  obtain ⟨u, hu⟩ := loc_of_secCoord (H _ x v₁ v₂ h₁ h₂) z l hl
  obtain ⟨u₁, hu₁⟩ := loc_of_secCoord h₁ z j hj
  obtain ⟨u₂, hu₂⟩ := loc_of_secCoord h₂ z k hk
  let e := (asIso (x.stalkMap z)).commRingCatIsoToRingEquiv
  refine ⟨Units.map e.symm.toMonoidHom (u₁ * u₂ * u⁻¹), fun i => e.injective ?_⟩
  rw [map_mul, map_mul]
  have a₁ : e (gs p (x z) _ ((th i.1).f j)) = _ := (SegreCoord.gs_stalkMap x p z _ hj _).symm.trans (hu₁ i.1)
  have a₂ : e (gs q (x z) _ ((th i.2).f k)) = _ := (SegreCoord.gs_stalkMap x q z _ hk _).symm.trans (hu₂ i.2)
  have a₃ : e (gs (𝟙 Y) (x z) _ ((th₂ i).f l)) = _ := (Geo.Tor.gs_stalkMap x z _ hl _).symm.trans (hu i)
  have a₄ : e (Units.map e.symm.toMonoidHom (u₁ * u₂ * u⁻¹)).val = (u₁ * u₂ * u⁻¹).val := e.apply_symm_apply _
  rw [a₁, a₂, a₃, a₄, map_mul, Units.val_mul, Units.val_mul]
  linear_combination (-(ev z (v₁ i.1) * ev z (v₂ i.2) * u₁.val * u₂.val)) * u.inv_mul
end GlobalTheory.ZV.SegreSquare
