-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.GV.pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:02:26.983776+00:00
-- url     : https://prove2.me/submissions/891086de-930f-481c-a118-c102e8aac7f5

import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Definitions.hex_68.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSymLiftCore
import Theorems.hex_dd.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull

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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
section GV
variable {X Y Y' : Scheme.{0}} (M : LB X)
variable {M} {F F' : ∀ (U : Type) [CommGroup U], ((Y ⟶ X) → U) → U} {v v'}
private lemma res_res_lemma {X : Scheme.{0}} {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (x : Γ(X, U)ˣ) :
    res h₂ (res h₁ x) = res (h₂.trans h₁) x := by
  ext
  simp only [res, Units.coe_map, MonoidHom.coe_coe]
  first
    | (rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl)
    | (rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]; rfl)
    | simp [← Functor.map_comp_apply]
    | simp
private lemma pullU_comp_toroidal_compactification {X Y Z : Scheme.{0}} (h : Z ⟶ Y) (f : Y ⟶ X) (U : X.Opens) (x : Γ(X, U)ˣ) :
    pullU (h ≫ f) U x = pullU h (f ⁻¹ᵁ U) (pullU f U x) := by
  first
    | rfl
    | (ext; rfl)
    | (ext; simp [pullU])
private lemma pullU_res_toroidal_compactification {X Y : Scheme.{0}} (f : Y ⟶ X) {U V : X.Opens} (p : V ≤ U) (x : Γ(X, U)ˣ) :
    pullU f V (res p x) = res (fun _ hy => p hy : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U) (pullU f U x) := by
  ext
  simp only [pullU, res, Units.coe_map, MonoidHom.coe_coe]
  first
    | exact congrArg (fun g => g.hom x.1) (f.naturality (homOfLE p).op)
    | exact (congrArg (fun g => g.hom x.1) (f.naturality (homOfLE p).op)).symm
    | (rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.naturality]; rfl)
    | simp [← CommRingCat.comp_apply, Scheme.Hom.naturality]
private lemma res_pullU_comp_eq_res_pullU_res_pullU {X Y Z : Scheme.{0}} (h : Z ⟶ Y) (f : Y ⟶ X) {U : X.Opens} {V : Y.Opens}
    {W : Z.Opens} (p : V ≤ f ⁻¹ᵁ U) (hB : W ≤ h ⁻¹ᵁ V) (q : W ≤ (h ≫ f) ⁻¹ᵁ U) (x : Γ(X, U)ˣ) :
    res q (pullU (h ≫ f) U x) = res hB (pullU h V (res p (pullU f U x))) := by
  rw [pullU_res_toroidal_compactification]
  erw [res_res_lemma]
  first
    | done
    | rfl
    | (erw [pullU_comp_toroidal_compactification]; done)
    | (erw [pullU_comp_toroidal_compactification]; rfl)
set_option maxHeartbeats 800000 in

private lemma isGen_pullGen_of_isGen {X Y Z : Scheme.{0}} (L : LB X) {K : Type} [Fintype K]
    (φ : K → (Y ⟶ X)) (ε : K → ℤ) (c : LB.Gen (LB.LinComb L φ ε)) (hc : c.IsGen) (h : Z ⟶ Y) :
    (LB.pullGen L φ ε c h).IsGen := by
  intro j j'
  have hP : ∀ i : K → L.ι, LB.wchart L (fun k => h ≫ φ k) i ≤ h ⁻¹ᵁ LB.wchart L φ i :=
    fun i _ hy => Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy k
  have hB : LB.wchart L (fun k => h ≫ φ k) j ⊓ LB.wchart L (fun k => h ≫ φ k) j' ≤
      h ⁻¹ᵁ (LB.wchart L φ j ⊓ LB.wchart L φ j') := by
    first
      | exact fun x hy => ⟨hP j hy.1, hP j' hy.2⟩
      | exact fun x hy => ⟨hP j (Opens.mem_inf.1 hy).1, hP j' (Opens.mem_inf.1 hy).2⟩
      | exact fun x hy => by simp only [Opens.mem_inf] at hy ⊢; exact ⟨hP j hy.1, hP j' hy.2⟩
  have e := congrArg (fun x => res hB (pullU h (LB.wchart L φ j ⊓ LB.wchart L φ j') x)) (hc j j')
  try dsimp only at e
  erw [map_mul, map_mul, pullU_res_toroidal_compactification, pullU_res_toroidal_compactification, res_res_lemma, res_res_lemma] at e
  have hg : (LB.LinComb L (fun k => h ≫ φ k) ε).g j j' =
      res hB (pullU h (LB.wchart L φ j ⊓ LB.wchart L φ j') ((LB.LinComb L φ ε).g j j')) := by
    dsimp only [LB.LinComb]
    erw [map_prod, map_prod]
    congr 1
    funext k
    erw [map_zpow, map_zpow]
    congr 1
    exact res_pullU_comp_eq_res_pullU_res_pullU (U := L.U (j k) ⊓ L.U (j' k)) h (φ k) _ hB _ (L.g (j k) (j' k))
  dsimp only [LB.pullGen]
  erw [res_res_lemma, res_res_lemma, e, hg]
  rfl
end GV
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L) (hG : GlobalFnsSt)
  (hA : IsAbelianScheme A)
include c hG hA
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {X Y Y' : Scheme.{0}} (M : LB X)
variable {M} {F F' : ∀ (U : Type) [CommGroup U], ((Y ⟶ X) → U) → U} {v v'}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GV
theorem _root_.solution (a : GV M F v) (g : Y' ⟶ Y) : GV M (fun U _ h => F U fun q => h (g ≫ q)) fun Z r z J => v Z (r ≫ g) z J := by
  obtain ⟨K, hK, φ, ε, u, hu, hF, hv⟩ := a
  refine ⟨K, hK, fun k => g ≫ φ k, ε, LB.pullGen (L := M) φ ε u g, isGen_pullGen_of_isGen M φ ε u hu g, ?_, ?_⟩
  · intro U _ h
    exact hF U fun q => h (g ≫ q)
  · intro Z r z J hJ
    rw [val_pull]
    · exact hv Z (r ≫ g) z J hJ
    all_goals first | assumption | exact hJ
end GV
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
