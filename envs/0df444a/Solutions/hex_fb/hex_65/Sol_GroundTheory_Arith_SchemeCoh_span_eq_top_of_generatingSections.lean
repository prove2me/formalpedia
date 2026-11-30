-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.span_eq_top_of_generatingSections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:07:47.093562+00:00
-- url     : https://prove2.me/submissions/bb8d6165-e0e5-4cc1-9b0e-12b085fccdf4

import Mathlib
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Theorems.hex_79.hex_e4.Thm_GroundTheory_Arith_SchemeCoh_free_section_eq_sum
import Theorems.hex_e4.hex_c0.Thm_GroundTheory_Arith_SchemeCoh_sections_val_eq_resF
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_99.hex_8d.Thm_GroundTheory_Arith_SchemeCoh_epi_modulesAbMap
import Theorems.hex_ab.hex_89.Thm_P2M_GroundTheory_Arith_SchemeCoh_freeHomEquiv_symm_app__Free_b4a87d1279e7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X Y : Scheme.{u}}
variable (i : X ⟶ Y)
attribute [local instance] Abelian.hasFiniteBiproducts
variable {Y : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (G : Y.Modules) [G.IsQuasicoherent]
    (σ : G.GeneratingSections) [σ.IsFiniteType] {V : Y.Opens} (hV : IsAffineOpen V) :
    Submodule.span Γ(Y, V) (Set.range fun k => resF G (le_top : V ≤ ⊤)
      (show Γ(G, ⊤) from (σ.s k).val (op ⊤))) = ⊤ := by
  classical
  have : Finite σ.I := (inferInstance : σ.IsFiniteType).finite
  have := Fintype.ofFinite σ.I
  set N := Submodule.span Γ(Y, V) (Set.range fun k => resF G (le_top : V ≤ ⊤)
      (show Γ(G, ⊤) from (σ.s k).val (op ⊤))) with hN
  let π : freeM Y σ.I ⟶ G := G.freeHomEquiv.symm σ.s
  have hπ : Epi π := ⟨fun g h e => σ.epi.left_cancellation g h e⟩
  have hab : Epi (modulesAbMap π) := epi_modulesAbMap π
  have hls := (Sheaf.isLocallySurjective_iff_epi' (φ := modulesAbMap π)).2 hab
  have hloc : ∀ g : Γ(G, V), ∀ y ∈ V, ∃ f : Γ(Y, V), y ∈ Y.basicOpen f ∧
      ∃ a : ℕ, f ^ a • g ∈ N := by
    intro g y hy
    have hmem := Presheaf.IsLocallySurjective.imageSieve_mem (self := hls) (U := V) g
    rw [Opens.mem_grothendieckTopology] at hmem
    obtain ⟨W, iW, ⟨z, hz⟩, hyW⟩ := hmem y hy
    obtain ⟨f, hfW, hyf⟩ := hV.exists_basicOpen_le (V := W) ⟨y, hyW⟩ hy
    have hDV : Y.basicOpen f ≤ V := Y.basicOpen_le f
    set x : σ.I → Γ(G, ⊤) := fun k => (show Γ(G, ⊤) from (σ.s k).val (op ⊤)) with hx
    obtain ⟨c, hc⟩ := free_section_eq_sum (Y := Y) (Y.basicOpen f)
      (resF (freeM Y σ.I) hfW (show Γ(freeM Y σ.I, W) from z))

    have hg : resF G hDV g = ∑ k, c k • resF G (le_top : Y.basicOpen f ≤ ⊤) (x k) := by
      have h1 : resF G hfW (π.app W z) = π.app (Y.basicOpen f) (resF (freeM Y σ.I) hfW z) :=
        (NatTrans.naturality_apply (modulesAbMap π).hom (homOfLE hfW).op z).symm
      have h2 : π.app W z = resF G iW.le g := hz
      rw [h2, resF_resF, hc] at h1
      rw [h1]
      change (π.val.app (op (Y.basicOpen f))) (∑ k, (SheafOfModules.ιFree k).val.app
        (op (Y.basicOpen f)) (c k)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [freeHomEquiv_symm_app_ιFree, sections_val_eq_resF]

    let _ : Algebra Γ(Y, V) Γ(Y, Y.basicOpen f) := (resO hDV).toAlgebra
    have := hV.isLocalization_basicOpen f
    choose n b hb using fun k => IsLocalization.Away.surj f (c k)
    let a := ∑ k, n k
    have hna : ∀ k, n k ≤ a := fun k => Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
    let b' : σ.I → Γ(Y, V) := fun k => b k * f ^ (a - n k)
    have hb' : ∀ k, resO hDV (b' k) = resO hDV f ^ a * c k := by
      intro k
      have := hb k
      change c k * resO hDV f ^ n k = resO hDV (b k) at this
      simp only [b', map_mul, map_pow, ← this]
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (hna k), mul_comm]
    let δ : Γ(G, V) := f ^ a • g - ∑ k, b' k • resF G (le_top : V ≤ ⊤) (x k)
    have hδ : resF G hDV δ = 0 := by
      simp only [δ, map_sub, map_sum, resF_smul, resF_resF, hg, Finset.smul_sum, smul_smul,
        map_pow, hb']
      rw [sub_self]
    obtain ⟨e, he⟩ := qcoh_exists_pow_smul_eq_zero G hV f δ hδ
    refine ⟨f, hyf, e + a, ?_⟩
    have : f ^ (e + a) • g = ∑ k, (f ^ e * b' k) • resF G (le_top : V ≤ ⊤) (x k) := by
      simp only [δ, smul_sub, Finset.smul_sum, smul_smul] at he
      rw [pow_add]
      exact sub_eq_zero.1 he
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [eq_top_iff]
  intro g _
  have hT : Ideal.span {f : Γ(Y, V) | ∃ a : ℕ, f ^ a • g ∈ N} = ⊤ := by
    rw [← hV.iSup_basicOpen_eq_self_iff]
    apply le_antisymm (iSup_le fun f => Y.basicOpen_le _)
    intro y hy
    obtain ⟨f, hyf, a, ha⟩ := hloc g y hy
    exact Opens.mem_iSup.2 ⟨⟨f, a, ha⟩, hyf⟩
  have hrad : Ideal.span {f : Γ(Y, V) | ∃ a : ℕ, f ^ a • g ∈ N} ≤ (N.colon {g}).radical :=
    Ideal.span_le.2 fun f ⟨a, ha⟩ => ⟨a, Submodule.mem_colon_singleton.2 ha⟩
  have hI : N.colon {g} = ⊤ := Ideal.radical_eq_top.1 (eq_top_iff.2 (hT ▸ hrad))
  have h1 : (1 : Γ(Y, V)) ∈ N.colon {g} := hI ▸ Submodule.mem_top
  simpa using Submodule.mem_colon_singleton.1 h1
end GroundTheory.Arith.SchemeCoh
