-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_sec_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:44:01.007322+00:00
-- url     : https://prove2.me/submissions/5fbcab22-062e-46d1-ac62-24e42be2e8cb

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_e8.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSecNeObj
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_8a.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_iso_linComb
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hS : SecBaseChangeAnySt) {R K : Type} [CommRing R] [IsLocalRing R] [Field K] (P : PolAV (Sp R))
    (g : R →+* K) {A' : Scheme.{0}} {p' : A' ⟶ Sp K} {φ : A' ⟶ P.A.left} (H : IsPullback φ p' P.A.hom (spMap g)) :
    ∃ β : LB.Sec P.L, ¬ ∀ y j, φ y ∈ P.L.U j → gs φ y _ (β.f j) = 0 := by
  obtain ⟨V, hV, b, hb⟩ := hS _ P 1 le_rfl (IsLocalRing.closedPoint R)
  have all : ∀ y : Sp R, y ∈ V := fun y =>
    (congrArg (fun U => y ∈ U) (Scheme.preimage_eq_top_of_closedPoint_mem (𝟙 (Sp R)) hV)).mpr trivial
  obtain ⟨n, hn⟩ : ∃ n : Sp R ⟶ V.toScheme, n ≫ V.ι = 𝟙 _ :=
    ⟨IsOpenImmersion.lift V.ι (𝟙 _) (by rintro _ ⟨y, rfl⟩; rw [Scheme.Opens.range_ι]; exact all _),
      IsOpenImmersion.lift_fac _ _ _⟩
  let T := overRes (T := baseOver (Sp R)) V
  let t : Sp K ⟶ T.left := spMap g ≫ n
  have ht : (baseAt t).hom = spMap g :=
    (Category.assoc _ _ _).trans ((congrArg (spMap g ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((Category.comp_id _).trans hn))).trans (Category.comp_id _))
  let ρ : P.A ⟶ T ⊗ P.A := lift (Over.homMk (P.A.hom ≫ n) ((Category.assoc _ _ _).trans ((congrArg (P.A.hom ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans hn))).trans (Category.comp_id _)))) (𝟙 _)
  have ρ₂ : ρ.left ≫ (snd T P.A).left = 𝟙 _ := congrArg (fun q => q.left) (lift_snd _ _ : ρ ≫ _ = _)
  have ρ₁ : ρ.left ≫ (fst T P.A).left = P.A.hom ≫ n := congrArg (fun q => q.left) (lift_fst _ _ : ρ ≫ _ = _)
  have hM := linComb_isLB P.L P.isLB (K := Fin 1) (fun _ => (snd T P.A).left) (fun _ => ((1 : ℕ) : ℤ))
  obtain ⟨w, hw⟩ := exists_iso_linComb (F := (snd T P.A).left) P.isLB (K := Fin 1) (fun _ => (snd T P.A).left)
    (fun _ => ((1 : ℕ) : ℤ)) (fun U _ k => by simp)
  obtain ⟨w', hw₂⟩ := LBIso.chartPull (chartPullSec P.L _ ρ.left ρ₂) (chartPullPull _ ρ.left ρ.left rfl) (LBIso.symm ⟨w, hw⟩)
  have i₀ : Fin (1 ^ P.g) := ⟨0, by simp⟩
  obtain ⟨β, hβ⟩ := sec_pull_down ((isGen_iff w').1 hw₂) hM P.isLB (b i₀)
  refine ⟨β, fun h0 => ?_⟩
  let h := homAt t ▷ P.A
  have hh := whiskerRight_snd (homAt t) P.A
  have pv : ∀ i j z, z ∈ (LPow P.A P.L ((1 : ℕ) : ℤ) (baseAt t)).U j → gs (𝟙 _) z _
      (resG _ (chart_le_res P.A P.L h hh _ j) ((h.left.app _).hom ((b i).f j))) =
      gs h.left z ((LPow P.A P.L ((1 : ℕ) : ℤ) T).U j) ((b i).f j) := fun i j z hz =>
    (gs_res (𝟙 _) z _ hz _).trans ((gs_pull (𝟙 _) h.left z _ (chart_le_res P.A P.L h hh _ j hz) _).trans
      (by rw [Category.id_comp]))
  have hl : h.left ≫ (snd T P.A).left = (snd (baseAt t) P.A).left := congrArg (fun q => q.left) hh
  let b' : Fin (1 ^ P.g) → LB.Sec (LPow P.A P.L ((1 : ℕ) : ℤ) (baseAt t)) := fun i =>
    ⟨fun j => resG _ (chart_le_res P.A P.L h hh _ j) ((h.left.app _).hom ((b i).f j)), fun j j' => fn_ext fun z hz => by
      refine ((gs_res (𝟙 _) z _ hz _).trans (pv i j z hz.1)).trans ((sec_trans (b i) h.left z
        (chart_le_res P.A P.L h hh _ j hz.1) (chart_le_res P.A P.L h hh _ j' hz.2)).trans (Eq.symm
        ((gs_mul (𝟙 _) z _ hz _ _).trans (congrArg₂ (· * ·) ((gs_unit (𝟙 _) z _ hz _).trans (congrArg Units.val
          ((gm_linComb P.L _ _ (𝟙 _) z j j' hz.1 hz.2).trans ?_))) ((gs_res (𝟙 _) z _ hz _).trans (pv i j' z hz.2))))))
      rw [Category.id_comp, ← hl]; rfl⟩
  have : Nontrivial Γ((baseAt t).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.injective.nontrivial
  refine (hb K t b' fun i j => rfl).1.ne_zero i₀ (Subtype.ext (funext fun j => fn_ext fun z hz => ?_))
  have sq : (snd (baseAt t) P.A).left ≫ P.A.hom = (fst (baseAt t) P.A).left ≫ spMap g :=
    pullback.condition.symm.trans (congrArg (_ ≫ ·) ht)
  have k₁ : H.lift _ _ sq ≫ φ = (snd (baseAt t) P.A).left := H.lift_fst _ _ _
  have e₁ : (snd (baseAt t) P.A).left ≫ ρ.left = h.left := by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ρ₁).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ n) sq).trans ((Category.assoc _ _ _).trans ?_))))
      exact (congrArg (fun q => q.left) (whiskerRight_fst (homAt t) P.A)).symm
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ρ₂).trans ((Category.comp_id _).trans hl.symm))
  obtain ⟨k, hk⟩ := exists_chart P.isLB ((snd (baseAt t) P.A).left z)
  have m₁ := chart_le_res P.A P.L h hh _ j hz
  have e₂ := hβ _ (snd (baseAt t) P.A).left z j k
    ((congrArg (fun q => q z ∈ (LPow P.A P.L ((1 : ℕ) : ℤ) T).U j) e₁).mpr m₁) hk
  have hk' : φ (H.lift _ _ sq z) ∈ P.L.U k := (congrArg (fun q => q z ∈ P.L.U k) k₁).mpr hk
  have e₀ := (gs_pull (𝟙 A') φ (H.lift _ _ sq z) _ hk' (β.f k)).trans
    ((congrArg (fun q => gs q _ _ (β.f k)) (Category.id_comp φ)).trans (h0 _ k hk'))
  have e₃ : gs (snd (baseAt t) P.A).left z _ (β.f k) = 0 := by
    rw [← k₁, ← gs_pull _ φ z _ hk', gs_stalkMap _ z _ hk', e₀, map_zero]
  rw [e₁, e₃, mul_zero] at e₂
  exact ((pv i₀ j z hz).trans e₂).trans (gs_zero (𝟙 _) z _ hz).symm
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
