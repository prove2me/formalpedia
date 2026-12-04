-- Prove2me | solution 1 for GlobalTheory.BoxTheta.exists_box_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:59:46.149954+00:00
-- url     : https://prove2.me/submissions/6017083a-ffd3-478f-83d4-366117c74c59

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Theorems.hex_1c.hex_8b.Thm_GlobalTheory_BoxTheta_bw_trans
import Theorems.hex_13.hex_c8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_rp__e27165827f88
import Theorems.hex_82.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gm_linCombIso
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxTheta
variable {X X' Y Y' Z : Scheme.{0}} {M : LB X} {M' : LB X'} {j : ℕ} {pr : Fin j → (X' ⟶ X)}
namespace GlobalTheory.BoxTheta
theorem _root_.solution (hM : M.IsLB) (hM' : M'.IsLB) {w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))} (hw : w.IsGen)
    {K : Type} [Fintype K] {φ' : K → (Y' ⟶ X')} {φ : Fin j → K → (Y ⟶ X)} {ε : K → ℤ} {ρ : Fin j → (Y' ⟶ Y)}
    (hψ : ∀ i a, φ' a ≫ pr i = ρ i ≫ φ i a) (t' : LB.Gen (LB.LinComb M' φ' ε)) (ht' : t'.IsGen)
    (t : ∀ i, LB.Gen (LB.LinComb M (φ i) ε)) (ht : ∀ i, (t i).IsGen) :
    ∃ c : Γ(Y', ⊤)ˣ, ∀ (y : Y') (J J'), Good M y J → Good M' y J' →
      (∏ a, bw w (φ' a) y (fun i => J (φ' a ≫ pr i)) (J' (φ' a)) ^ ε a) * val t' (𝟙 _) y J' =
        gm (𝟙 _) y ⊤ c * ∏ i, val (t i) (ρ i) y J := by
  let W : (K → Fin j → M.ι) × (K → M'.ι) → Y'.Opens := fun p =>
    LB.wchart (LB.LinComb M pr (fun _ => 1)) φ' p.1 ⊓ LB.wchart M' φ' p.2
  have le : ∀ p i, W p ≤ ρ i ⁻¹ᵁ LB.wchart M (φ i) (fun a => p.1 a i) := fun p i y hy =>
    Set.mem_iInter.2 fun a => (congrArg (fun q => q y ∈ M.U (p.1 a i)) (hψ i a)).mp
      (Set.mem_iInter.1 (Set.mem_iInter.1 hy.1 a) i)
  obtain ⟨u, hu⟩ : ∃ u : ∀ p, Γ(Y', W p)ˣ, ∀ p y, y ∈ W p → gm (𝟙 Y') y (W p) (u p) =
      (∏ a, bw w (φ' a) y (p.1 a) (p.2 a) ^ ε a) * gm (𝟙 Y') y (LB.wchart M' φ' p.2) (t'.s p.2) *
        (∏ i, gm (ρ i) y (LB.wchart M (φ i) (fun a => p.1 a i)) ((t i).s (fun a => p.1 a i)))⁻¹ := by
    refine ⟨fun p => @id (Γ(Y', W p)ˣ) ((LB.linCombIso w φ' ε).s p) * res inf_le_right (t'.s p.2) *
      (∏ i, res (le p i) (pullU (ρ i) _ ((t i).s (fun a => p.1 a i))))⁻¹, fun p y hy => ?_⟩
    have E₁ := gm_linCombIso w φ' ε (𝟙 Y') y p.1 p.2 hy
    simp only [Category.id_comp] at E₁
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_mul _ _ _).trans (congrArg₂ (· * ·) E₁
      (gm_res (𝟙 Y') y inf_le_right hy _))) ((map_inv _ _).trans (congrArg (·⁻¹) ((map_prod _ _ _).trans
      (Finset.prod_congr rfl fun i _ => gm_rp₁ (ρ i) y _ _ (le p i) hy _)))))
  obtain ⟨c, hc⟩ := glue_unit ⊤ W (fun _ => le_top) (fun y _ => by
      choose I hI using fun χ : Y' ⟶ X => exists_chart hM (χ y)
      choose I' hI' using fun χ : Y' ⟶ X' => exists_chart hM' (χ y)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨(fun a i => I (φ' a ≫ pr i), fun a => I' (φ' a)),
        Set.mem_iInter.2 fun a => Set.mem_iInter.2 fun i => hI (φ' a ≫ pr i), Set.mem_iInter.2 fun a => hI' (φ' a)⟩) u
    (fun p q y hy => by
      have b : ∀ a, bw w (φ' a) y (p.1 a) (p.2 a) = _ := fun a => bw_trans hw (φ' a) y (jN' := q.1 a) (k' := q.2 a)
        ⟨Set.mem_iInter.1 hy.1.1 a, Set.mem_iInter.1 hy.1.2 a⟩ ⟨Set.mem_iInter.1 hy.2.1 a, Set.mem_iInter.1 hy.2.2 a⟩
      have g' := gen_trans ht' (𝟙 Y') y hy.1.2 hy.2.2
      have g := fun i => gen_trans (ht i) (ρ i) y (le p i hy.1) (le q i hy.2)
      rw [hu p y hy.1, hu q y hy.2, g']
      simp only [b, g, trF, hψ, Category.id_comp, mul_zpow, Finset.prod_mul_distrib, inv_zpow, Finset.prod_inv_distrib,
        ← Finset.prod_zpow]
      rw [Finset.prod_comm]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel)
  refine ⟨c, fun y J J' hJ hJ' => ?_⟩
  have hy : y ∈ W (fun a i => J (φ' a ≫ pr i), fun a => J' (φ' a)) :=
    ⟨Set.mem_iInter.2 fun a => Set.mem_iInter.2 fun i => hJ (φ' a ≫ pr i), Set.mem_iInter.2 fun a => hJ' (φ' a)⟩
  have e := (gm_res (𝟙 Y') y le_top hy c).symm.trans ((congrArg (gm (𝟙 Y') y _) (hc _)).trans (hu _ y hy))
  rw [e, val_of t' _ y J' (fun a => J' (φ' a)) (fun a => by rw [Category.id_comp])]
  simp only [fun i => val_of (t i) (ρ i) y J (fun a => J (φ' a ≫ pr i)) (fun a => congrArg J (hψ i a).symm),
    inv_mul_cancel_right]
end GlobalTheory.BoxTheta
