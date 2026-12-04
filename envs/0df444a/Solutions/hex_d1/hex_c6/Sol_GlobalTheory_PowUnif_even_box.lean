-- Prove2me | solution 1 for GlobalTheory.PowUnif.even_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:17.220158+00:00
-- url     : https://prove2.me/submissions/f1da4c36-cb58-45c0-b0ce-92ada3a76755

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_35.hex_63.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ChangeChart
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_22.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvenAlong
import Theorems.hex_85.hex_f2.Thm_GlobalTheory_PowUnif_EvenAlong_stalk
import Theorems.hex_fd.hex_cc.Thm_GlobalTheory_EvenPull_even_stalk
import Theorems.hex_5e.hex_ad.Thm_GlobalTheory_PowUnif_gm_box_pull
import Theorems.hex_65.hex_8e.Thm_GlobalTheory_PowUnif_rel_box
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.PowUnif
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BoxFamily GlobalTheory.UnifPullRig
variable {B B' G G' T T' S S₀ : Scheme.{0}} {M : LB B} {M' : LB B'} {L : LB G} {j : ℕ}
  {pr : Fin j → (B' ⟶ B)} {prG : Fin j → (G' ⟶ G)} {p : T ⟶ B} {p' : T' ⟶ B'} {f : T ⟶ G} {f' : T' ⟶ G'}
namespace GlobalTheory.PowUnif
theorem _root_.solution (hM : M.IsLB) (hM' : M'.IsLB) (hL : L.IsLB)
    {w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))} {we : LB.Iso (L.pull f) (M.pull p)}
    {we' : LB.Iso ((LB.LinComb L prG (fun _ => 1)).pull f') (M'.pull p')} {h : Fin j → (T' ⟶ T)}
    (hwe : we.IsGen) (Q : BoxSquare w we we' h)
    (hF : ∀ i, h i ≫ f = f' ≫ prG i) (hE : ∀ i, p' ≫ pr i = h i ≫ p)
    {iT : T ⟶ T} {iG : G ⟶ G} {iB : B ⟶ B} {iT' : T' ⟶ T'} {iG' : G' ⟶ G'} {iB' : B' ⟶ B'}
    (ih : ∀ i, iT' ≫ h i = h i ≫ iT) (iF : iT ≫ f = f ≫ iG) (iP : iT ≫ p = p ≫ iB) (iP' : iT' ≫ p' = p' ≫ iB')
    (hG : ∀ i k, (![iG', 𝟙 G'] : Fin 2 → _) k ≫ prG i = prG i ≫ (![iG, 𝟙 G] : Fin 2 → _) k)
    (s : LB.Gen (LB.LinComb L (K := Fin 2) ![iG, 𝟙 G] ![1, -1])) (hs : s.IsGen)
    (σ : LB.Gen (LB.LinComb M (K := Fin 2) ![iB, 𝟙 B] ![1, -1]))
    (σ' : LB.Gen (LB.LinComb M' (K := Fin 2) ![iB', 𝟙 B'] ![1, -1]))
    (hσ : ∀ (y : T') J J', Good M y J → Good M' y J' →
      om w y J J' (p' ≫ iB') * (om w y J J' p')⁻¹ * val σ' p' y J' = ∏ i, val σ (p' ≫ pr i) y J)
    (ev : EvenAlong we iT s σ) :
    EvenAlong we' iT' (GeneratorPullback.boxGen L prG _ _ (fun i => GeneratorPullback.pullAlong L (prG i) (prG i) _ _ _ (hG i) s)) σ' := by
  intro jS' jT' _ cT V h₁ h₂ h₃ h₄
  refine unit_ext fun z hz => ?_
  obtain ⟨k₁, k₂⟩ := GlobalTheory.EvenPull.even_stalk we'
    (GeneratorPullback.boxGen L prG _ _ (fun i => GeneratorPullback.pullAlong L (prG i) (prG i) _ _ _ (hG i) s)) σ' jS' jT' V h₁ h₂ h₃ h₄
    (𝟙 T') z hz
  refine k₁.trans (Eq.trans ?_ k₂.symm)
  clear k₁ k₂
  have c₀ : ∀ i k, (![iT', 𝟙 T'] : Fin 2 → _) k ≫ h i = (![h i ≫ iT, h i] : Fin 2 → _) k :=
    fun i => Fin.forall_fin_two.2 ⟨ih i, Category.id_comp _⟩
  have c₁ : ∀ i k, ((![iT', 𝟙 T'] : Fin 2 → _) k ≫ h i) ≫ f = (h i ≫ f) ≫ (![iG, 𝟙 G] : Fin 2 → _) k :=
    fun i => Fin.forall_fin_two.2 ⟨by
      show (iT' ≫ h i) ≫ f = (h i ≫ f) ≫ iG
      rw [ih, Category.assoc, iF, Category.assoc], by
      show (𝟙 T' ≫ h i) ≫ f = (h i ≫ f) ≫ 𝟙 G
      rw [Category.id_comp, Category.comp_id]⟩
  have c₃ : ∀ i k, ((![iT', 𝟙 T'] : Fin 2 → _) k ≫ h i) ≫ p = (h i ≫ p) ≫ (![iB, 𝟙 B] : Fin 2 → _) k :=
    fun i => Fin.forall_fin_two.2 ⟨by
      show (iT' ≫ h i) ≫ p = (h i ≫ p) ≫ iB
      rw [ih, Category.assoc, iP, Category.assoc], by
      show (𝟙 T' ≫ h i) ≫ p = (h i ≫ p) ≫ 𝟙 B
      rw [Category.id_comp, Category.comp_id]⟩
  have mL : ∀ k i, (![iG, 𝟙 G] : Fin 2 → (G ⟶ G)) k ((h i ≫ f) z) ∈ L.U (jS' k i) := fun k i => by
    have a : ((f' ≫ (![iG', 𝟙 G'] : Fin 2 → (G' ⟶ G')) k) ≫ prG i) z ∈ L.U (jS' k i) :=
      Set.mem_iInter.1 (Set.mem_iInter.1 (h₄ hz) k) i
    rw [Category.assoc, hG, ← Category.assoc, ← hF] at a
    exact a
  have HM : ∀ J J', Good M z J → Good M' z J' →
      (∏ k, om w z J J' (p' ≫ (![iB', 𝟙 B'] : Fin 2 → _) k) ^ (![1, -1] : Fin 2 → ℤ) k) * val σ' p' z J' =
        ∏ i, val σ (h i ≫ p) z J := fun J J' hJ hJ' => by
    have e := hσ z J J' hJ hJ'
    simp only [hE] at e
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Category.comp_id, zpow_one, zpow_neg]
    exact e
  have HU : ∀ i J N, Good M z J → Good L z N → val σ (h i ≫ p) z J =
      (∏ k, Geo.Tor.gw we ((![iT', 𝟙 T'] : Fin 2 → _) k ≫ h i) z (J ((h i ≫ p) ≫ (![iB, 𝟙 B] : Fin 2 → _) k))
        (fun _ => N ((h i ≫ f) ≫ (![iG, 𝟙 G] : Fin 2 → _) k)) ^ (![1, -1] : Fin 2 → ℤ) k) * val s (h i ≫ f) z N :=
    fun i J N hJ hN => by
      simp only [c₀]
      exact ev.stalk iF iP (h i) z _ _
        (fun a b e => congrArg N ((Category.assoc _ _ _).trans ((congrArg (h i ≫ ·) e).trans
          (Category.assoc _ _ _).symm)))
        (fun a b e => congrArg J ((Category.assoc _ _ _).trans ((congrArg (h i ≫ ·) e).trans
          (Category.assoc _ _ _).symm)))
        (fun k => hN ((h i ≫ f) ≫ (![iG, 𝟙 G] : Fin 2 → _) k)) (fun k => hJ ((h i ≫ p) ≫ (![iB, 𝟙 B] : Fin 2 → _) k))
  have key := rel_box hM hM' hL hwe Q hF hE (K := Fin 2) (ε := ![1, -1]) z ![iT', 𝟙 T'] hs σ σ' p'
    (fun i => h i ≫ p) (fun i => h i ≫ f) c₁
    (Fin.forall_fin_two.2 ⟨iP', (Category.id_comp _).trans (Category.comp_id _).symm⟩) c₃ HM HU
    jS' jT' cT (fun k => Set.mem_iInter.1 (h₁ hz) k) mL
  have e := gm_box_pull L prG prG hG (fun _ => s) f' z jS' (h₄ hz)
  rw [Fin.prod_univ_two] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, zpow_neg, hF] at key
  rw [Category.id_comp, Category.id_comp, Category.id_comp]
  refine Eq.trans ?_ (congrArg₂ (· * ·) rfl e).symm
  rw [key, mul_right_comm, inv_mul_cancel_right]
end GlobalTheory.PowUnif
