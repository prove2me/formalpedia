-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.finite_of_finite_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:08:52.986397+00:00
-- url     : https://prove2.me/submissions/ea407c4c-c321-4878-9e11-21d92c2899f6

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Theorems.hex_f9.hex_2a.Thm_GroundTheory_Arith_SchemeCoh_exists_pow_smul_mem_span
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable (F : X.Modules) [F.IsQuasicoherent]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) (s : Finset Γ(X, U))
    (hs : Ideal.span (s : Set Γ(X, U)) = ⊤)
    (h : ∀ f ∈ s, Module.Finite Γ(X, X.basicOpen f) Γ(F, X.basicOpen f)) :
    Module.Finite Γ(X, U) Γ(F, U) := by
  classical
  have gens : ∀ f : s, ∃ (r : ℕ) (m : Fin r → Γ(F, U)), Submodule.span Γ(X, X.basicOpen f.1)
      (Set.range fun i => resF F (X.basicOpen_le f.1) (m i)) = ⊤ := by
    intro f
    have := h f.1 f.2
    obtain ⟨r, gen, hgen⟩ := Module.Finite.exists_fin (R := Γ(X, X.basicOpen f.1))
      (M := Γ(F, X.basicOpen f.1))
    choose e m hm using fun i => qcoh_exists_res_eq F hU f.1 (gen i)
    refine ⟨r, m, eq_top_iff.2 ?_⟩
    rw [← hgen, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hu : IsUnit (resO (X.basicOpen_le f.1) f.1 ^ e i) :=
      (X.toRingedSpace.isUnit_res_basicOpen f.1).pow (e i)
    refine (Submodule.smul_mem_iff_of_isUnit _ hu).mp ?_
    rw [← hm i]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose r m hm using gens
  let N := Submodule.span Γ(X, U) (Set.range fun p : (Σ f : s, Fin (r f)) => m p.1 p.2)
  refine ⟨⟨(Finset.univ : Finset (Σ f : s, Fin (r f))).image (fun p => m p.1 p.2), ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  rintro x -
  have hpow : ∀ f : s, ∃ n : ℕ, f.1 ^ n • x ∈ N := by
    intro f
    obtain ⟨n, hn⟩ := exists_pow_smul_mem_span F hU f.1 (m f) (hm f) x
    refine ⟨n, Submodule.span_mono ?_ hn⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨f, i⟩, rfl⟩
  choose n hn using hpow
  let K := ∑ f, n f
  have hnK : ∀ f, n f ≤ K := fun f => Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ f)
  let I : Ideal Γ(X, U) := N.comap (LinearMap.toSpanSingleton Γ(X, U) Γ(F, U) x)
  have hI : Ideal.span ((fun a => a ^ K) '' (s : Set Γ(X, U))) ≤ I := by
    rw [Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    change f ^ K • x ∈ N
    rw [← Nat.sub_add_cancel (hnK ⟨f, hf⟩), pow_add, mul_smul]
    exact Submodule.smul_mem _ _ (hn ⟨f, hf⟩)
  rw [Ideal.span_pow_eq_top _ hs K, top_le_iff] at hI
  have h1 : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
  simpa [I] using h1
end GroundTheory.Arith.SchemeCoh
