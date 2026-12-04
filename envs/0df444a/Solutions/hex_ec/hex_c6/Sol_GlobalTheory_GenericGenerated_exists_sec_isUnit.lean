-- Prove2me | solution 1 for GlobalTheory.GenericGenerated.exists_sec_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:06:52.461493+00:00
-- url     : https://prove2.me/submissions/eaddf1bc-8a8d-432b-9229-a0a5d333eb03

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Theorems.hex_ab.hex_85.Thm_GlobalTheory_GenericGenerated_gs_secOfIso
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_01.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_linComb
import Theorems.hex_64.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_nonzeroLocus
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.GenericGenerated
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.GenericGenerated
theorem _root_.solution {X X' Y W Z : Scheme.{0}} {L : LB X} {M : LB X'} (hL : L.IsLB) (hM : M.IsLB)
    (g : Y ⟶ X) (gi : X ⟶ Y) (e₁ : gi ≫ g = 𝟙 X) (e₂ : g ≫ gi = 𝟙 Y) (p : Y ⟶ X')
    (H : LBIso (L.pull g) (M.pull p)) (i : W ⟶ X) (ρ : Y ⟶ W) (hρ : ρ ≫ i = g) (k : ℕ)
    (s : LB.Sec (LB.LinComb L (K := Fin k) (fun _ => i) (fun _ => 1))) (r : Z ⟶ Y) (z : Z)
    (hs : ρ (r z) ∈ nonzeroLocus s) (J : (Z ⟶ X') → M.ι) (hJ : Good M z J) :
    ∃ t : LB.Sec (LB.LinComb M (K := Fin 1) (fun _ => p) (fun _ => (k : ℤ))), IsUnit (sval t r z J) := by
  obtain ⟨w, hw⟩ : LBIso L (M.pull (gi ≫ p)) :=
    LBIso.chartPull (chartPullSec L g gi e₁)
      (chartPullSame M (fun _ : PUnit => gi ≫ p) (fun _ => p) (fun _ => 1) gi fun _ => rfl) H
  have H₂ := iso_linComb ((isGen_iff w).1 hw) (fun _ : Fin 1 => g) (fun _ => (k : ℤ))
  have ep : (fun _ : Fin 1 => g ≫ gi ≫ p) = fun _ => p := by
    funext _; rw [← Category.assoc, e₂, Category.id_comp]
  rw [ep] at H₂
  obtain ⟨u, hu⟩ := LBIso.symm H₂
  choose I hI using fun χ : Z ⟶ X => exists_chart hL (χ z)
  have hI' : Good L z I := hI
  have h1 : (LB.oneGen L (Y := Y)).IsGen := fun i j => (map_one _).trans
    ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm
  obtain ⟨s', hs'⟩ := exists_sec hL (φ' := fun _ : Fin 1 => g) (ε' := fun _ => (k : ℤ))
    (fun V _ h => by simp [Fintype.prod_sum_type, hρ])
    (pullMulSec s ρ (LB.oneGen L (Y := Y)) h1)
  have u₁ : IsUnit (sval s (r ≫ ρ) z I) := by
    obtain ⟨j, hj, hu⟩ := (mem_nonzeroLocus s _).1 hs
    have hj' : (r ≫ ρ) z ∈ LB.wchart L (fun _ : Fin k => i) j := hj
    have h₁ : IsUnit (gs (r ≫ ρ) z (LB.wchart L (fun _ : Fin k => i) j) (s.f j)) :=
      (congrArg IsUnit (gs_stalkMap (r ≫ ρ) z _ hj' _)).mpr (hu.map _)
    exact isUnit_of_mul_isUnit_right ((congrArg IsUnit (sec_trans s (r ≫ ρ) z hj' (hI'.mem _ _))).mp h₁)
  have u₂ : IsUnit (sval s' r z I) := by
    rw [hs' Z r z I hI', sval_pullMulSec s ρ _ _ r z hI']
    exact u₁.mul (Units.isUnit _)
  refine ⟨secOfIso s' hu (linComb_isLB M hM _ _) (linComb_isLB L hL _ _), ?_⟩
  have e := gs_secOfIso u s' hu (linComb_isLB M hM _ _) (linComb_isLB L hL _ _)
    (fun _ => J (r ≫ p)) (fun _ => I (r ≫ g)) r z
    ⟨hJ.mem (fun _ : Fin 1 => p) r, hI'.mem (fun _ : Fin 1 => g) r⟩
  exact (congrArg IsUnit e).mpr ((Units.isUnit _).mul u₂)
end GlobalTheory.GenericGenerated
