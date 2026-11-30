-- Prove2me | solution 1 for GlobalTheory.GenSpread.exists_lb_of_isLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:27:22.417162+00:00
-- url     : https://prove2.me/submissions/3e94d4c1-7f2d-4727-b9be-cdf7b15538fe

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSpreadsOutFromGenericFibreProper
import Theorems.hex_22.hex_97.Thm_GlobalTheory_GenSpread_exists_isLB_of_isLimit
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_07.hex_91.Thm_GlobalTheory_exists_common_refinement
import Theorems.hex_ee.hex_d3.Thm_GlobalTheory_gm_res_pullU
import Theorems.hex_68.hex_fa.Thm_GlobalTheory_lbIso_of_chartPull
import Theorems.hex_b0.hex_29.Thm_P2M_GlobalTheory_exists_unit___eq_ea6a0a298c88
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.GenSpread
set_option backward.isDefEq.respectTransparency false
variable {I : Type} [SmallCategory I] [IsCofiltered I]
  (D : I ⥤ Scheme.{0}) {X : Scheme.{0}} (π : ∀ i, X ⟶ D.obj i)
  (w : ∀ {i j} (f : i ⟶ j), π i ≫ D.map f = π j) (hc : IsLimit (schemeConeOfFamily D π w))
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
include hc
namespace GlobalTheory.GenSpread
theorem _root_.solution {i : I} [CompactSpace (D.obj i)] [CompactSpace X]
    (hsep : ∀ U V : (D.obj i).Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V))
    (hπ : Topology.IsInducing (π i)) (L₀ : LB X) (hL : L₀.IsLB) :
    ∃ (j : I) (L : LB (D.obj j)), L.IsLB ∧ LBIso L₀ (L.pull (π j)) := by
  have loc : ∀ x : X, ∃ (V : (D.obj i).Opens) (c : L₀.ι),
      IsAffineOpen V ∧ π i x ∈ V ∧ π i ⁻¹ᵁ V ≤ L₀.U c := by
    intro x
    obtain ⟨c, hc⟩ := exists_chart hL x
    obtain ⟨W, hW, hW'⟩ := hπ.isOpen_iff.1 (L₀.U c).isOpen
    have hx : π i x ∈ W := hW'.ge hc
    obtain ⟨_, ⟨V, hV, rfl⟩, hx, hle⟩ := (D.obj i).isBasis_affineOpens.exists_subset_of_mem_open hx hW
    exact ⟨V, c, hV, hx, fun y hy => hW'.le (hle hy)⟩
  choose V c hV hx hle using loc
  obtain ⟨σ, hσ⟩ := CompactSpace.elim_nhds_subcover (fun x => ((π i ⁻¹ᵁ V x : X.Opens) : Set X))
    (fun x => (π i ⁻¹ᵁ V x).isOpen.mem_nhds (hx x))
  have cov : ∀ x : X, ∃ a : σ, π i x ∈ V a := fun x => by
    obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.1 (hσ.ge (Set.mem_univ x))
    exact ⟨⟨a, ha⟩, hx⟩
  have le : ∀ {j k : I} (f : j ⟶ i) (g : k ⟶ j) (U : (D.obj i).Opens),
      D.map (g ≫ f) ⁻¹ᵁ U ≤ D.map g ⁻¹ᵁ (D.map f ⁻¹ᵁ U) := fun f g U => by
    rw [D.map_comp, Scheme.Hom.comp_preimage]
  have l : ∀ a b, π i ⁻¹ᵁ (V a ⊓ V b) ≤ L₀.U (c a) ⊓ L₀.U (c b) := fun a b _ hy => ⟨hle a hy.1, hle b hy.2⟩
  obtain ⟨j, f, hj⟩ := exists_common_refinement (i := i)
    (fun (p : σ × σ) j f => ∃ t : Γ(D.obj j, D.map f ⁻¹ᵁ (V p.1 ⊓ V p.2))ˣ, ∀ y : X,
      y ∈ π i ⁻¹ᵁ (V p.1 ⊓ V p.2) →
      gm (π j) y (D.map f ⁻¹ᵁ (V p.1 ⊓ V p.2)) t = gm (𝟙 X) y _ (res (l p.1 p.2) (L₀.g _ _)))
    (by
      rintro p j f k g ⟨t, ht⟩
      refine ⟨res (le f g _) (pullU (D.map g) _ t), fun y hy => ?_⟩
      have hy' := cone_preimage_le D π w (g ≫ f) _ hy
      refine (gm_res_pullU (π k) (D.map g) y (le f g (V p.1 ⊓ V p.2)) hy' t).trans ?_
      rw [w g]
      exact ht y hy)
    (fun p => exists_unit_π_eq D π w hc (hsep _ _ (hV _) (hV _)) _)
  choose t ht using hj
  let M : LB (D.obj j) := ⟨σ, fun a => D.map f ⁻¹ᵁ V a, fun a b => t (a, b)⟩
  have mem : ∀ (y : X) (a : σ), π j y ∈ M.U a ↔ π i y ∈ V a := fun y a => by
    rw [← w f]; rfl
  have val : ∀ (y : X) (a b : σ), π j y ∈ M.U a → π j y ∈ M.U b →
      gm (π j) y _ (M.g a b) = gm (𝟙 X) y _ (L₀.g (c a) (c b)) := fun y a b ha hb =>
    have hy : y ∈ π i ⁻¹ᵁ (V a ⊓ V b) := ⟨(mem y a).1 ha, (mem y b).1 hb⟩
    (ht (a, b) y hy).trans (gm_res _ y _ hy _)
  have : CompactSpace (D.obj j) := QuasiCompact.compactSpace_of_compactSpace (D.map f)
  have : Finite M.ι := inferInstanceAs (Finite σ)
  obtain ⟨k, g, hk⟩ := exists_isLB_of_isLimit D π w hc M
    (fun a b e => ((hsep _ _ (hsep _ _ (hV a) (hV b)) (hV e)).preimage (D.map f)).isCompact)
    (fun y => (cov y).imp fun a ha => (mem y a).2 ha)
    (fun y a b e ha hb he => by
      rw [val y a b ha hb, val y b e hb he, val y a e ha he]
      exact gm_cocycle hL (𝟙 X) y (hle a ((mem y a).1 ha)) (hle b ((mem y b).1 hb)) (hle e ((mem y e).1 he)))
  have mem' : ∀ (y : X) J, y ∈ ((M.pull (D.map g)).pull (π k)).U J → π j y ∈ M.U (J PUnit.unit PUnit.unit) :=
    fun y J hy => by
      rw [← w g]
      have hy' : π k y ∈ (M.pull (D.map g)).U (J PUnit.unit) := mem_pull.1 hy
      exact (mem_pull (F := D.map g)).1 hy'
  refine ⟨k, _, hk, (lbIso_of_chartPull (B' := (M.pull (D.map g)).pull (π k))
    ⟨fun J => c (J PUnit.unit PUnit.unit).1, fun J y hy => hle _ ((mem y _).1 (mem' y J hy)),
      fun y J J' hJ hJ' => ?_⟩ hL).symm⟩
  rw [gm_pull_g _ _ (𝟙 _) y J J' hJ hJ', Category.id_comp,
    gm_pull_g M _ (π k) y _ _ (mem_pull.1 hJ) (mem_pull.1 hJ'), w g]
  exact val y _ _ (mem' y J hJ) (mem' y J' hJ')
end GlobalTheory.GenSpread
