-- Prove2me | solution 1 for GlobalTheory.LBDescent.exists_lb_of_isLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:08:53.616833+00:00
-- url     : https://prove2.me/submissions/0bc42f62-ec5f-4922-aff2-9adf303bc51c

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_61.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleDescentToSubfield
import Theorems.hex_f7.hex_96.Thm_GlobalTheory_LBDescent_exists_unit_eq
import Theorems.hex_05.hex_aa.Thm_GlobalTheory_LBDescent_pull_isLB_of_germ
import Theorems.hex_1b.hex_bf.Thm_GlobalTheory_LBDescent_exists_cocycle
import Theorems.hex_27.hex_4a.Thm_GlobalTheory_FGAbove_exists_mem
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_07.hex_91.Thm_GlobalTheory_exists_common_refinement
import Theorems.hex_ee.hex_d3.Thm_GlobalTheory_gm_res_pullU
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.LBDescent
variable {I : Type} [SmallCategory I] [IsCofiltered I]
variable (D : I ⥤ Scheme.{0}) {X : Scheme.{0}} (π : ∀ i, X ⟶ D.obj i)
  (w : ∀ {i j} (f : i ⟶ j), π i ≫ D.map f = π j) (hc : IsLimit (schemeConeOfFamily D π w))
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
include hc
namespace GlobalTheory.LBDescent
theorem _root_.solution (L : LB X) (hL : L.IsLB) :
    ∃ (k : I) (M : LB (D.obj k)), M.IsLB ∧ LBIso L (M.pull (π k)) := by
  have : CompactSpace X := Scheme.compactSpace_of_isLimit D _ hc
  have loc : ∀ x : X, ∃ (W : X.Opens) (e : L.ι), IsAffineOpen W ∧ x ∈ W ∧ W ≤ L.U e := by
    intro x
    obtain ⟨p, hp⟩ := exists_chart hL x
    obtain ⟨_, ⟨V, hV, rfl⟩, hx, hle⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hp (L.U p).isOpen
    exact ⟨V, p, hV, hx, hle⟩
  choose W e hW hx hle using loc
  obtain ⟨σ, hσ⟩ := CompactSpace.elim_nhds_subcover (fun x => (W x : Set X))
    (fun x => (W x).isOpen.mem_nhds (hx x))
  have cov : IsOpenCover (fun a : σ => W a) := top_le_iff.1 fun x _ => by
    obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.1 (hσ.ge (Set.mem_univ x))
    exact Opens.mem_iSup.2 ⟨⟨a, ha⟩, hx⟩
  obtain ⟨i, V, hV, hVW⟩ := Scheme.exists_isOpenCover_and_isAffine_of_finite D _ hc
    (fun a : σ => W a) cov (fun a => hW a)
  have hle' : ∀ a : σ, π i ⁻¹ᵁ V a ≤ L.U (e a) := fun a => (hVW a).2.ge.trans (hle a)
  have l : ∀ a b : σ, π i ⁻¹ᵁ (V a ⊓ V b) ≤ L.U (e a) ⊓ L.U (e b) := fun a b y hy =>
    ⟨hle' a hy.1, hle' b hy.2⟩
  have le : ∀ {j k : I} (f : j ⟶ i) (g : k ⟶ j) (U : (D.obj i).Opens),
      D.map (g ≫ f) ⁻¹ᵁ U ≤ D.map g ⁻¹ᵁ (D.map f ⁻¹ᵁ U) := fun f g U => by
    rw [D.map_comp, Scheme.Hom.comp_preimage]
  obtain ⟨j, f, hj⟩ := exists_common_refinement (i := i)
    (fun (p : σ × σ) j f => ∃ t : Γ(D.obj j, D.map f ⁻¹ᵁ (V p.1 ⊓ V p.2))ˣ, ∀ y : X,
      y ∈ π i ⁻¹ᵁ (V p.1 ⊓ V p.2) → gm (π j) y (D.map f ⁻¹ᵁ (V p.1 ⊓ V p.2)) t =
        gm (𝟙 X) y (π i ⁻¹ᵁ (V p.1 ⊓ V p.2)) (res (l p.1 p.2) (L.g (e p.1) (e p.2))))
    (by
      rintro a j f k g ⟨t, ht⟩
      refine ⟨res (le f g _) (pullU (D.map g) _ t), fun y hy => ?_⟩
      have hy' := cone_preimage_le D π w (g ≫ f) _ hy
      refine (gm_res_pullU (π k) (D.map g) y (le f g (V a.1 ⊓ V a.2)) hy' t).trans ?_
      rw [w g]
      exact ht y hy)
    (fun p => exists_unit_eq D π w hc (QuasiSeparatedSpace.inter_isCompact _ _ (V p.1).isOpen
      (hVW p.1).1.isCompact (V p.2).isOpen (hVW p.2).1.isCompact) _)
  choose t ht using hj
  let M : LB (D.obj j) := ⟨σ, fun a => D.map f ⁻¹ᵁ V a, fun a b => t (a, b)⟩
  have mem : ∀ (y : X) a, π j y ∈ M.U a → y ∈ π i ⁻¹ᵁ V a := fun y a h => by
    rw [← w f]; exact h
  have val : ∀ (y : X) a b, π j y ∈ M.U a → π j y ∈ M.U b →
      gm (π j) y (M.U a ⊓ M.U b) (M.g a b) = gm (𝟙 X) y _ (L.g (e a.1) (e b.1)) := fun y a b ha hb =>
    have hy : y ∈ π i ⁻¹ᵁ (V a ⊓ V b) := ⟨mem y a ha, mem y b hb⟩
    (ht (a, b) y hy).trans (gm_res (𝟙 X) y _ hy _)
  have : Finite M.ι := inferInstanceAs (Finite σ)
  obtain ⟨k, g, hk⟩ := exists_cocycle D π w hc M
    (fun a => ((hVW a).1.preimage (D.map f)).isCompact) (fun y a b c ha hb hc' => by
      rw [val y a b ha hb, val y b c hb hc', val y a c ha hc']
      exact gm_cocycle hL (𝟙 X) y (hle' a (mem y a ha)) (hle' b (mem y b hb)) (hle' c (mem y c hc')))
  refine ⟨k, M.pull (D.map g), pull_isLB_of_germ M _ (fun y => hV.exists_mem (D.map f y)) hk, ?_⟩
  have c₁ : ChartPull (M.pull (π j)) L (𝟙 X) :=
    { idx := fun J => e (J PUnit.unit).1
      le := fun J y hy => hle' _ (mem y _ (mem_pull.1 hy))
      g := fun y J J' hJ hJ' => (gm_pull_g M (π j) (𝟙 X) y J J' hJ hJ').trans
        (val y _ _ (mem_pull.1 hJ) (mem_pull.1 hJ')) }
  exact LBIso.chartPull (chartPullId L)
    (chartPullLinComb M (D.map g) (fun _ : PUnit => π k) (fun _ => π j) (fun _ => 1) (𝟙 X)
      (fun _ => (w g).trans (Category.id_comp _).symm))
    (LBIso.chartPull (chartPullId L) c₁ (PolBaseChange.lbIso_refl hL))
end GlobalTheory.LBDescent
