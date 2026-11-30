-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.iso_unique_of_rig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:01:01.440946+00:00
-- url     : https://prove2.me/submissions/6fc0bf2c-42ff-4dd1-8c6d-0b73c71d2777

import Definitions.hex_38.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfTrivial
import Definitions.hex_13.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsoUniqueOfRig
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
private theorem exists_global_unit_of_compatible_of_iSup_eq {X : Scheme.{0}} {J : Type} (U : J → X.Opens) (hU : ⨆ i, U i = ⊤)
    (r : ∀ i, Γ(X, U i)ˣ)
    (hr : ∀ i j, res (inf_le_left : U i ⊓ U j ≤ U i) (r i) = res (inf_le_right : U i ⊓ U j ≤ U j) (r j)) :
    ∃ u : Γ(X, ⊤)ˣ, ∀ i, res (le_top : U i ≤ ⊤) u = r i := by
  have hc : (⊤ : X.Opens) ≤ iSup U := hU.ge
  obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hc
    (fun i => (r i).val) (fun i j => congrArg Units.val (hr i j))
  obtain ⟨s', hs', -⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hc
    (fun i => ((r i)⁻¹).val)
    (fun i j => congrArg Units.val (show res (inf_le_left : U i ⊓ U j ≤ U i) (r i)⁻¹ =
      res (inf_le_right : U i ⊓ U j ≤ U j) (r j)⁻¹ by rw [map_inv, map_inv, hr i j]))
  have hss : s * s' = 1 := by
    refine X.sheaf.eq_of_locally_eq' U ⊤ (fun _ => homOfLE le_top) hc _ _ fun i => ?_
    have h1 := hs i
    have h2 := hs' i
    rw [map_mul, map_one, h1, h2]
    exact (r i).mul_inv
  exact ⟨Units.mkOfMulEqOne (s : Γ(X, ⊤)) s' hss, fun i => Units.ext (hs i)⟩
private theorem units_eq_of_res_eq_of_le_iSup {Y : Scheme.{0}} {J : Type} (V : J → Y.Opens) (W : Y.Opens) (hVW : ∀ i, V i ≤ W)
    (hW : W ≤ ⨆ i, V i) (s t : Γ(Y, W)ˣ) (h : ∀ i, res (hVW i) s = res (hVW i) t) : s = t :=
  Units.ext (Y.sheaf.eq_of_locally_eq' V W (fun i => homOfLE (hVW i)) hW _ _ fun i => congrArg Units.val (h i))
private theorem app_rs_eq_rs_app' {X Y : Scheme.{0}} (f : Y ⟶ X) {U : X.Opens} (U' : X.Opens) (hU : U' ≤ U) {V : Y.Opens}
    (h1 : V ≤ f ⁻¹ᵁ U') (h2 : V ≤ f ⁻¹ᵁ U) (x : Γ(X, U)ˣ) :
    res h2 (pullU f U x) = res h1 (pullU f U' (res hU x)) := by
  apply Units.ext
  change (f.app U ≫ Y.presheaf.map (homOfLE h2).op).hom x.val =
    (X.presheaf.map (homOfLE hU).op ≫ f.app U' ≫ Y.presheaf.map (homOfLE h1).op).hom x.val
  rw [Scheme.Hom.naturality_assoc, ← Functor.map_comp]
  rfl
private theorem apply_default_eq_of_prod_eq_of_unique {K G : Type*} [Fintype K] [Unique K] [CommMonoid G] (f g : K → G)
    (h : ∏ k, f k = ∏ k, g k) : f default = g default := by
  rwa [Fintype.prod_unique, Fintype.prod_unique] at h
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hG : Out.GlobalFnsSt) {S X₀ : Scheme.{0}} (A : Over S) [GrpObj A] (hA : IsAbelianScheme A)
    {M : LB A.left} {M₀ : LB X₀} (hM : M.IsLB) (hM₀ : M₀.IsLB) {φ : A.left ⟶ X₀}
    {w₁ w₂ : LB.Iso M (M₀.pull φ)} (g₁ : w₁.IsGen) (g₂ : w₂.IsGen) {a : LB.Gen (M.pull (eSec A))}
    {b : LB.Gen ((M₀.pull φ).pull (eSec A))}
    (m₁ : LB.Gen.Maps (LB.linCombIso w₁ (K := PUnit) (fun _ => eSec A) (fun _ => 1)) a b)
    (m₂ : LB.Gen.Maps (LB.linCombIso w₂ (K := PUnit) (fun _ => eSec A) (fun _ => 1)) a b) : w₁ = w₂ := by
  have hcov : ⨆ q, (LB.div (M₀.pull φ) M).U q = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx₀ : φ.base x ∈ (⨆ i, M₀.U i) := by rw [hM₀.cover]; trivial
    have hx : x ∈ (⨆ j, M.U j) := by rw [hM.cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx₀
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨(fun _ => i, j), ?_⟩
    exact ⟨Set.mem_iInter.2 fun _ => hi, hj⟩
  obtain ⟨u, hu⟩ := exists_global_unit_of_compatible_of_iSup_eq (LB.div (M₀.pull φ) M).U hcov (fun q => w₁.s q / w₂.s q) fun q q' => by
    rw [map_div, map_div, g₁ q q', g₂ q q']
    exact mul_div_mul_left_eq_div _ _ _
  have hcovY : (eSec A) ⁻¹ᵁ (⊤ : A.left.Opens) ≤
      ⨆ p, (LB.div ((M₀.pull φ).pull (eSec A)) (M.pull (eSec A))).U p := by
    intro y _
    have hx : (eSec A).base y ∈ (⨆ q, (LB.div (M₀.pull φ) M).U q) := by rw [hcov]; trivial
    obtain ⟨q, hq⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨(fun _ => q.1, fun _ => q.2), ?_⟩
    exact ⟨Set.mem_iInter.2 fun _ => hq.1, Set.mem_iInter.2 fun _ => hq.2⟩
  have hc : pullU (eSec A) ⊤ u = 1 := by
    refine units_eq_of_res_eq_of_le_iSup _ _ (fun _ _ _ => by trivial) hcovY _ _ fun p => ?_
    rw [map_one]
    have E := mul_right_cancel ((m₁ p).symm.trans (m₂ p))
    simp only [id_eq, LB.linCombIso, Fintype.prod_unique, zpow_one] at E
    refine (app_rs_eq_rs_app' (eSec A) ((LB.div (M₀.pull φ) M).U (p.1 default, p.2 default)) le_top ?_ _ u).trans ?_
    · exact le_inf (inf_le_left.trans (LB.wchart_le _ _ p.1 default))
        (inf_le_right.trans (LB.wchart_le _ _ p.2 default))
    · refine (congrArg (fun z => res _ (pullU (eSec A) _ z)) (hu (p.1 default, p.2 default))).trans ?_
      try dsimp only
      rw [map_div, map_div, div_eq_one]
      exact apply_default_eq_of_prod_eq_of_unique _ _ E
  have hc' : (eSec A).appTop.hom (u : Γ(A.left, ⊤)) = 1 := congrArg Units.val hc
  obtain ⟨v, hv⟩ := (hG S A hA).2 (u : Γ(A.left, ⊤))
  have hw : eSec A ≫ A.hom = (𝟙_ (Over S)).hom := by
    exact Over.w _
  have key : (eSec A).appTop.hom (A.hom.appTop.hom v) = v := by
    have h3 : (eSec A).appTop.hom (A.hom.appTop.hom v) = (eSec A ≫ A.hom).appTop.hom v := by
      rfl
    rw [h3, hw]
    rfl
  have hv1 : v = 1 := by rw [← key, hv]; exact hc'
  have hu1 : u = 1 := Units.ext (by rw [← hv, hv1, map_one, Units.val_one])
  have hq : ∀ q, w₁.s q = w₂.s q := fun q => by
    have h := hu q
    rw [hu1, map_one] at h
    exact div_eq_one.1 h.symm
  cases w₁
  cases w₂
  congr 1
  funext q
  exact hq q
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
