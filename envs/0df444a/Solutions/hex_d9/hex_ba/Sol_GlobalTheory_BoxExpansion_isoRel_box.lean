-- Prove2me | solution 1 for GlobalTheory.BoxExpansion.isoRel_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:48:40.402334+00:00
-- url     : https://prove2.me/submissions/b94c11cd-5167-4d56-847a-e195115ff7ba

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Theorems.hex_9b.hex_67.Thm_GlobalTheory_BoxExpansion_isoRel_val
import Theorems.hex_74.hex_be.Thm_GlobalTheory_BoxExpansion_isoRel_of_val
import Theorems.hex_11.hex_2a.Thm_GlobalTheory_BoxExpansion_secLin_val
import Theorems.hex_fc.hex_cf.Thm_GlobalTheory_BoxExpansion_constVal_eq
import Theorems.hex_5f.hex_37.Thm_GlobalTheory_BoxExpansion_prod_sum_reindex
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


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
open GlobalTheory GlobalTheory.BoxExpansion
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange
variable {F : Type} [CommRing F] {j : ℕ} {n : Fin j → ℕ} {N : ℕ} (e : Fin N ≃ ∀ i, Fin (n i)) (C : F)
  (c : ∀ i, Fin (n i) → F)
variable {X X' Γ Γ' Y Y' T T' E E' : Scheme.{0}} {L : LB X} {L' : LB X'} {M : LB Γ} {M' : LB Γ'}
  {pr : Fin j → (X' ⟶ X)} {qr : Fin j → (Γ' ⟶ Γ)} {f₁ : Y ⟶ X} {f₂ : Y ⟶ Γ} {f₁' : Y' ⟶ X'} {f₂' : Y' ⟶ Γ'}
  {ρ : Fin j → (Y' ⟶ Y)}
namespace GlobalTheory.BoxExpansion
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) (hM : M.IsLB) (hM' : M'.IsLB)
    (e₁ : ∀ i, f₁' ≫ pr i = ρ i ≫ f₁) (e₂ : ∀ i, f₂' ≫ qr i = ρ i ≫ f₂)
    (wA : LB.Iso L' (LB.LinComb L pr (fun _ => 1))) (wL : LB.Iso M' (LB.LinComb M qr (fun _ => 1)))
    (w : LB.Iso (L.pull f₁) (M.pull f₂)) (w' : LB.Iso (L'.pull f₁') (M'.pull f₂')) (u : Γ(Y', ⊤)ˣ)
    (hu : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (a : Fin j → L.ι) (a' : L'.ι) (b : Fin j → M.ι) (b' : M'.ι),
      (∀ i, pr i (f₁' (r z)) ∈ L.U (a i)) → f₁' (r z) ∈ L'.U a' → (∀ i, qr i (f₂' (r z)) ∈ M.U (b i)) →
      f₂' (r z) ∈ M'.U b' →
      bw wL (r ≫ f₂') z b b' * pw w' r z a' b' =
        gm r z ⊤ u * ((∏ i, pw w (r ≫ ρ i) z (a i) (b i)) * bw wA (r ≫ f₁') z a a'))
    {k : ℕ} {m : T ⟶ Y} {m' : T' ⟶ Y'} {τ : Fin j → (T' ⟶ T)} {g : E ⟶ X} {g' : E' ⟶ X'} {h : T ⟶ E} {h' : T' ⟶ E'}
    {κ : Fin j → (E' ⟶ E)} {π' : T' ⟶ Spec (CommRingCat.of F)} {π : T ⟶ Spec (CommRingCat.of F)}
    (e₃ : ∀ i, τ i ≫ m = m' ≫ ρ i) (e₄ : ∀ i, h' ≫ κ i = τ i ≫ h) (e₅ : h' ≫ g' = m' ≫ f₁') (e₆ : ∀ i, τ i ≫ π = π')
    (hC : ∀ y, (gm m' y ⊤ u ^ k).val = constVal π' y C)
    (t : Fin j → LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => g) (fun _ => (k : ℤ))))
    (t' : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => g') (fun _ => (k : ℤ))))
    (ht : ∀ y J J', Good L y J → Good L' y J' →
      (bw wA (h' ≫ g') y (fun i => J ((h' ≫ g') ≫ pr i)) (J' (h' ≫ g')) ^ k).val * sval t' h' y J' =
        ∏ i, sval (t i) (h' ≫ κ i) y J)
    (s : Fin j → LB.Sec (LB.LinComb M (K := Fin 1) (fun _ => m ≫ f₂) (fun _ => (k : ℤ))))
    (s' : LB.Sec (LB.LinComb M' (K := Fin 1) (fun _ => m' ≫ f₂') (fun _ => (k : ℤ))))
    (σ : ∀ i, Fin (n i) → H0 M k) (σ' : Fin N → H0 M' k)
    (hσ : ∀ l y J J', Good M y J → Good M' y J' →
      (bw wL (m' ≫ f₂') y (fun i => J ((m' ≫ f₂') ≫ qr i)) (J' (m' ≫ f₂')) ^ k).val * sval (σ' l) (m' ≫ f₂') y J' =
        ∏ i, sval (σ i (e l i)) ((m' ≫ f₂') ≫ qr i) y J)
    (hR : ∀ i, GeneratorPullback.IsoRelM L M f₁ f₂ w m k g h (t i) (m ≫ f₂) (𝟙 T) (s i))
    (hs : ∀ i, GeneratorPullback.SecLin M (fun _ : Fin 1 => m ≫ f₂) (fun _ => (k : ℤ)) (s i) (fun _ : Fin 1 => 𝟙 Γ)
      (fun _ => (k : ℤ)) (σ i) (m ≫ f₂) (fun a => scal π (c i a)))
    (hs' : GeneratorPullback.SecLin M' (fun _ : Fin 1 => m' ≫ f₂') (fun _ => (k : ℤ)) s' (fun _ : Fin 1 => 𝟙 Γ')
      (fun _ => (k : ℤ)) σ' (m' ≫ f₂') (fun l => scal π' (C * ∏ i, c i (e l i)))) :
    GeneratorPullback.IsoRelM L' M' f₁' f₂' w' m' k g' h' t' (m' ≫ f₂') (𝟙 T') s' := by
  refine isoRel_of_val hL' hM' e₅ (Category.id_comp _) fun y J' I' hJ' hI' => ?_
  choose J hJ using fun χ : T' ⟶ X => exists_chart hL (χ y)
  choose I hI using fun χ : T' ⟶ Γ => exists_chart hM (χ y)
  have hJ : Good L y J := hJ
  have hI : Good M y I := hI
  have c₁ : ∀ i, (m' ≫ ρ i) ≫ f₁ = (m' ≫ f₁') ≫ pr i := fun i => by rw [Category.assoc, Category.assoc, e₁]
  have c₂ : ∀ i, (m' ≫ ρ i) ≫ f₂ = (m' ≫ f₂') ≫ qr i := fun i => by rw [Category.assoc, Category.assoc, e₂]
  have c₃ : ∀ i, τ i ≫ m ≫ f₂ = (m' ≫ f₂') ≫ qr i := fun i => by rw [← c₂, ← e₃, Category.assoc]
  have a₀ := hu _ m' y (fun i => J ((m' ≫ f₁') ≫ pr i)) (J' (m' ≫ f₁')) (fun i => I ((m' ≫ f₂') ≫ qr i))
    (I' (m' ≫ f₂')) (fun i => hJ ((m' ≫ f₁') ≫ pr i)) (hJ' (m' ≫ f₁')) (fun i => hI ((m' ≫ f₂') ≫ qr i))
    (hI' (m' ≫ f₂'))
  have a₁ := ht y J J' hJ hJ'
  have a₂ := fun l => hσ l y I I' hI hI'
  have a₃ := fun i => secLin_val (hs i) (τ i) y hI
  have a₄ := secLin_val hs' (𝟙 _) y hI'
  have a₅ := fun i => isoRel_val (hR i) (τ i) y hJ hI
  have a₆ := (hC y).trans (constVal_eq _ _ _)
  simp only [gs_scal, e₆, constVal_eq, c₃, Category.id_comp] at a₃ a₄
  simp only [Category.comp_id, e₃, c₁, c₂] at a₅
  simp only [e₅, e₄] at a₁
  refine (Units.mul_right_inj (bw wL (m' ≫ f₂') y (fun i => I ((m' ≫ f₂') ≫ qr i)) (I' (m' ≫ f₂')) ^ k)).1 ?_
  rw [← _root_.mul_assoc, ← Units.val_mul, ← mul_pow, a₀, mul_pow, mul_pow, Units.val_mul, Units.val_mul, a₆,
    _root_.mul_assoc, _root_.mul_assoc, a₁, ← Finset.prod_pow, Units.coe_prod, ← Finset.prod_mul_distrib,
    ← Finset.prod_congr rfl fun i _ => a₅ i, Finset.prod_congr rfl fun i _ => a₃ i, ← prod_sum_reindex _ e, a₄,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [← a₂ l, mul_left_comm]
end GlobalTheory.BoxExpansion
