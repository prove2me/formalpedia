-- Prove2me | solution 1 for GlobalTheory.GenLimit.exists_generator_stage_of_unit_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:08:18.494009+00:00
-- url     : https://prove2.me/submissions/d5466f27-1a5f-4f57-b8d4-86fb286947c8

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
import Theorems.hex_6f.hex_a8.Thm_GlobalTheory_GenLimit_exists_gen_of_subcover
import Theorems.hex_3d.hex_92.Thm_GlobalTheory_GenLimit_exists_forall_of_cofiltered
import Theorems.hex_11.hex_5f.Thm_GlobalTheory_GenLimit_gm_mul_comp
import Theorems.hex_13.hex_c8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_rp__e27165827f88
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GenLimit
variable {I : Type} [Category.{0} I] [IsCofiltered I] (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
namespace GlobalTheory.GenLimit
theorem _root_.solution [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    {P : Scheme.{0}} (ρ : ∀ j, P ⟶ D.obj j) (hw : ∀ {j i : I} (f : j ⟶ i), ρ j ≫ D.map f = ρ i)
    (H₁ : ∀ {i : I} (U : (D.obj i).Opens) (_ : IsCompact (U : Set (D.obj i))) (s : Γ(P, ρ i ⁻¹ᵁ U)ˣ),
      ∃ (j : I) (f : j ⟶ i) (t : Γ(D.obj j, D.map f ⁻¹ᵁ U)ˣ),
        ∀ z, ρ i z ∈ U → gm (ρ j) z _ t = gm (𝟙 P) z _ s)
    (H₂ : ∀ {i : I} (U : (D.obj i).Opens) (_ : IsCompact (U : Set (D.obj i))) (s t : Γ(D.obj i, U)ˣ),
      (∀ z, ρ i z ∈ U → gm (ρ i) z _ s = gm (ρ i) z _ t) →
      ∃ (j : I) (f : j ⟶ i), ∀ y, D.map f y ∈ U → gm (D.map f) y _ s = gm (D.map f) y _ t)
    {i : I} {M : LB (D.obj i)} (hM : M.IsLB) (h : ∃ t : LB.Gen (M.pull (ρ i)), t.IsGen) :
    ∃ (j : I) (f : j ⟶ i) (t : LB.Gen (M.pull (D.map f))), t.IsGen := by
  obtain ⟨t, ht⟩ := h
  have loc : ∀ x : D.obj i, ∃ (a : M.ι) (W : (D.obj i).Opens),
      IsCompact (W : Set (D.obj i)) ∧ x ∈ W ∧ W ≤ M.U a := fun x => by
    obtain ⟨a, ha⟩ := exists_chart hM x
    obtain ⟨_, ⟨W, hW : IsAffineOpen W, rfl⟩, hx, hle⟩ :=
      (D.obj i).isBasis_affineOpens.exists_subset_of_mem_open ha (M.U a).isOpen
    exact ⟨a, W, hW.isCompact, hx, hle⟩
  choose a₀ W₀ hc₀ hx₀ hle₀ using loc
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun x => (W₀ x : Set (D.obj i)))
    (fun x => (W₀ x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hx₀ x⟩)
  let W : S → (D.obj i).Opens := fun k => W₀ k
  let a : S → M.ι := fun k => a₀ k
  have hW : ∀ y, ∃ k, y ∈ W k := fun y => by
    obtain ⟨k, hk, hy⟩ := Set.mem_iUnion₂.1 (hS (Set.mem_univ y))
    exact ⟨⟨k, hk⟩, hy⟩
  have hle : ∀ k, W k ≤ M.U (a k) := fun k => hle₀ k
  have hle' : ∀ {Y : Scheme.{0}} (q : Y ⟶ D.obj i) k, q ⁻¹ᵁ W k ≤ (M.pull q).U (fun _ => a k) :=
    fun q k y hy => mem_pull.2 (hle k hy)
  let u : ∀ k, Γ(P, ρ i ⁻¹ᵁ W k)ˣ := fun k => res (hle' _ k) (t.s fun _ => a k)
  have hu : ∀ k l z, ρ i z ∈ W k → ρ i z ∈ W l →
      gm (𝟙 P) z _ (u k) = gm (ρ i) z _ (M.g (a k) (a l)) * gm (𝟙 P) z _ (u l) := by
    intro k l z hk hl
    have hm : z ∈ (M.pull (ρ i)).U (fun _ => a k) ⊓ (M.pull (ρ i)).U (fun _ => a l) :=
      ⟨hle' _ k hk, hle' _ l hl⟩
    have e := (gm_res (𝟙 P) z _ hm _).symm.trans ((congrArg (gm (𝟙 P) z _)
      (ht (fun _ => a k) (fun _ => a l))).trans ((map_mul _ _ _).trans
        (congrArg₂ (· * ·) (gm_pull_g M _ (𝟙 P) z _ _ hm.1 hm.2) (gm_res (𝟙 P) z _ hm _))))
    rw [Category.id_comp] at e
    exact (gm_res (𝟙 P) z (hle' (ρ i) k) hk _).trans (e.trans
      (congrArg₂ (· * ·) rfl (gm_res (𝟙 P) z (hle' (ρ i) l) hl _).symm))
  have hmap : ∀ {j j' : I} (g : j' ⟶ j) (f : j ⟶ i) (U : (D.obj i).Opens),
      D.map (g ≫ f) ⁻¹ᵁ U ≤ D.map g ⁻¹ᵁ (D.map f ⁻¹ᵁ U) := fun g f U => by
    rw [D.map_comp]; exact le_rfl
  have hπ : ∀ {j : I} (f : j ⟶ i) (z : P), D.map f (ρ j z) = ρ i z := fun f z =>
    congrArg (fun q => q z) (hw f)
  have hcW : ∀ k, IsCompact (W k : Set (D.obj i)) := fun k => hc₀ k
  clear_value u W a
  let Q : S → ∀ j, (j ⟶ i) → Prop := fun k j f => ∃ v : Γ(D.obj j, D.map f ⁻¹ᵁ W k)ˣ,
      ∀ z, ρ i z ∈ W k → gm (ρ j) z _ v = gm (𝟙 P) z _ (u k)
  have Qmono : ∀ k j j' (g : j' ⟶ j) (f : j ⟶ i), Q k j f → Q k j' (g ≫ f) := by
    rintro k j j' g f ⟨v, hv⟩
    refine ⟨res (hmap g f _) (pullU (D.map g) _ v), fun z hz => ?_⟩
    have m : ρ j' z ∈ D.map (g ≫ f) ⁻¹ᵁ W k := by
      show D.map (g ≫ f) (ρ j' z) ∈ W k
      rw [hπ]; exact hz
    refine (gm_res _ _ _ m _).trans
      ((gm_pull (ρ j') (D.map g) z (D.map f ⁻¹ᵁ W k) (hmap g f _ m) v).trans ?_)
    rw [hw g]
    exact hv z hz
  obtain ⟨j, f, hv⟩ := exists_forall_of_cofiltered Q Qmono (fun k => H₁ (W k) (hcW k) (u k))
  choose v hv using hv
  let Q' : S × S → ∀ n, (n ⟶ j) → Prop := fun p n g =>
    ∀ y, D.map g y ∈ D.map f ⁻¹ᵁ (W p.1 ⊓ W p.2) →
      gm (D.map g) y _ (v p.1) =
        gm (D.map g ≫ D.map f) y _ (M.g (a p.1) (a p.2)) * gm (D.map g) y _ (v p.2)
  have Q'mono : ∀ p n n' (g' : n' ⟶ n) (g : n ⟶ j), Q' p n g → Q' p n' (g' ≫ g) := by
    intro p n n' g' g H y hy
    have hy' : D.map g (D.map g' y) ∈ D.map f ⁻¹ᵁ (W p.1 ⊓ W p.2) := by
      rw [D.map_comp] at hy; exact hy
    rw [D.map_comp, Category.assoc]
    exact gm_mul_comp (D.map g') (D.map g) (D.map g ≫ D.map f) y
      (U := D.map f ⁻¹ᵁ W p.1) (V := D.map f ⁻¹ᵁ W p.2) (W := M.U (a p.1) ⊓ M.U (a p.2)) hy'.1 hy'.2
      ⟨hle _ hy'.1, hle _ hy'.2⟩ (H (D.map g' y) hy')
  have Q'ex : ∀ p, ∃ n g, Q' p n g := by
    intro p
    have l₁ : D.map f ⁻¹ᵁ (W p.1 ⊓ W p.2) ≤ D.map f ⁻¹ᵁ W p.1 := fun _ h => h.1
    have l₂ : D.map f ⁻¹ᵁ (W p.1 ⊓ W p.2) ≤ D.map f ⁻¹ᵁ W p.2 := fun _ h => h.2
    have l₃ : D.map f ⁻¹ᵁ (W p.1 ⊓ W p.2) ≤ D.map f ⁻¹ᵁ (M.U (a p.1) ⊓ M.U (a p.2)) :=
      fun _ h => ⟨hle _ h.1, hle _ h.2⟩
    have key : ∀ {Y : Scheme.{0}} (q : Y ⟶ D.obj j) (y : Y), q y ∈ D.map f ⁻¹ᵁ (W p.1 ⊓ W p.2) →
        gm q y _ (res l₃ (pullU (D.map f) _ (M.g (a p.1) (a p.2))) * res l₂ (v p.2)) =
          gm (q ≫ D.map f) y _ (M.g (a p.1) (a p.2)) * gm q y _ (v p.2) := fun q y hy =>
      (map_mul _ _ _).trans (congrArg₂ (· * ·) ((gm_res q y l₃ hy _).trans
        (gm_pull q (D.map f) y (M.U (a p.1) ⊓ M.U (a p.2)) (l₃ hy) _)) (gm_res q y l₂ hy _))
    have hcp : IsCompact ((W p.1 ⊓ W p.2 : (D.obj i).Opens) : Set (D.obj i)) :=
      QuasiSeparatedSpace.inter_isCompact _ _ (W p.1).isOpen (hcW p.1) (W p.2).isOpen (hcW p.2)
    obtain ⟨n, g, H⟩ := H₂ (D.map f ⁻¹ᵁ (W p.1 ⊓ W p.2)) ((D.map f).isCompact_preimage hcp)
      (res l₁ (v p.1)) (res l₃ (pullU (D.map f) _ (M.g (a p.1) (a p.2))) * res l₂ (v p.2))
      (fun z hz => by
        have m : ρ i z ∈ W p.1 ⊓ W p.2 := by
          rw [← hπ f z]; exact hz
        refine (gm_res (ρ j) z l₁ hz _).trans (Eq.trans ?_ (key (ρ j) z hz).symm)
        rw [hw f, hv _ z m.1, hv _ z m.2]
        exact hu _ _ z m.1 m.2)
    exact ⟨n, g, fun y hy =>
      (gm_res (D.map g) y l₁ hy _).symm.trans ((H y hy).trans (key (D.map g) y hy))⟩
  obtain ⟨n, g, hg⟩ := exists_forall_of_cofiltered Q' Q'mono Q'ex
  refine ⟨n, g ≫ f, exists_gen_of_subcover (pull_isLB hM _) (fun k => D.map (g ≫ f) ⁻¹ᵁ W k)
    (fun y => hW (D.map (g ≫ f) y)) (fun k _ => a k) (hle' (D.map (g ≫ f)))
    (fun k => res (hmap g f _) (pullU (D.map g) _ (v k))) fun k l y hk hl => ?_⟩
  refine (gm_rp₁ _ y _ _ _ hk _).trans ((hg (k, l) y ⟨hmap g f _ hk, hmap g f _ hl⟩).trans
    (congrArg₂ (· * ·) ?_ (gm_rp₁ _ y _ _ _ hl _).symm))
  refine Eq.trans ?_ (gm_pull_g M _ (𝟙 _) y _ _ (hle' _ k hk) (hle' _ l hl)).symm
  rw [Category.id_comp, D.map_comp]
end GlobalTheory.GenLimit
