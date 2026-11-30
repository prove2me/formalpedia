-- Prove2me | solution 1 for PositivityTheory.Xgn.MonogenicSeparating.adjoin_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:00:32.225343+00:00
-- url     : https://prove2.me/submissions/caf1a437-5c73-445e-a470-c4e836933429

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsMonogenicSeparating
import Theorems.hex_4e.hex_cb.Thm_PositivityTheory_Xgn_MonogenicSeparating_hom_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MonogenicSeparating
open Polynomial TensorProduct
namespace PositivityTheory.Xgn.MonogenicSeparating
theorem _root_.solution {O V R : Type} [CommRing O] [CommRing V] [IsLocalRing V] [CommRing R]
    [Algebra V R] [Module.Finite V R] (c : O →+* V) (φ : O →+* R)
    (hgen : Submodule.span V (Set.range φ) = ⊤) (π : O)
    (hπ0 : c π ∈ IsLocalRing.maximalIdeal V)
    (hsep : ∀ a : O, ∃ h : ℤ[X], aeval a h ∈ (IsLocalRing.maximalIdeal V).comap c ∧
      aeval a (derivative h) ∉ (IsLocalRing.maximalIdeal V).comap c)
    (hπ : ∀ b ∈ (IsLocalRing.maximalIdeal V).comap c, ∃ t,
      t ∉ (IsLocalRing.maximalIdeal V).comap c ∧ π ∣ t * b)
    (hnil : ∀ a, ∃ n, (φ a - algebraMap V R (c a)) ^ n ∈
      (IsLocalRing.maximalIdeal V).map (algebraMap V R)) :
    Algebra.adjoin V {φ π} = ⊤ := by
  have hgen1 : ∀ a : O, ∃ z : R, φ a - algebraMap V R (c a) - φ π * z ∈
      (IsLocalRing.maximalIdeal V).map (algebraMap V R) := by
    obtain ⟨I, hIdef⟩ : ∃ I : Ideal R,
        I = (IsLocalRing.maximalIdeal V).map (algebraMap V R) ⊔ Ideal.span {φ π} := ⟨_, rfl⟩
    have hJI : (IsLocalRing.maximalIdeal V).map (algebraMap V R) ≤ I := by
      rw [hIdef]
      exact le_sup_left
    have hπI : φ π ∈ I := by
      rw [hIdef]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hC0 : ((Ideal.Quotient.mk I).comp φ) π = 0 := by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hπI
    have hC1 : ∀ b ∈ (IsLocalRing.maximalIdeal V).comap c,
        ((Ideal.Quotient.mk I).comp ((algebraMap V R).comp c)) b = 0 := by
      intro b hb
      rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hJI (Ideal.mem_map_of_mem _ (Ideal.mem_comap.mp hb))
    have hC2 : ∀ b, b ∉ (IsLocalRing.maximalIdeal V).comap c →
        IsUnit (((Ideal.Quotient.mk I).comp ((algebraMap V R).comp c)) b) := by
      intro b hb
      have hcb : IsUnit (c b) := by
        by_contra hcon
        exact hb (Ideal.mem_comap.mpr
          ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hcon)))
      exact hcb.map ((Ideal.Quotient.mk I).comp (algebraMap V R))
    have hC3 : ∀ a, IsNilpotent (((Ideal.Quotient.mk I).comp φ) a -
        ((Ideal.Quotient.mk I).comp ((algebraMap V R).comp c)) a) := by
      intro a
      obtain ⟨n, hn⟩ := hnil a
      refine ⟨n, ?_⟩
      simp only [RingHom.comp_apply]
      rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact hJI hn
    intro a
    have hI := PositivityTheory.Xgn.MonogenicSeparating.hom_eq
      ((IsLocalRing.maximalIdeal V).comap c) π hsep hπ _ _ hC0 hC1 hC2 hC3 a
    simp only [RingHom.comp_apply] at hI
    rw [Ideal.Quotient.eq, hIdef] at hI
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hI
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    refine ⟨w, ?_⟩
    have hw : φ a - algebraMap V R (c a) - φ π * w = y := by
      rw [← hyz]
      ring
    rw [hw]
    exact hy
  have hdecomp : ∀ y : R, ∃ v : V, ∃ z : R, y - algebraMap V R v - φ π * z ∈
      (IsLocalRing.maximalIdeal V).map (algebraMap V R) := by
    intro y
    have hy : y ∈ Submodule.span V (Set.range φ) := by
      rw [hgen]
      exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨z, hz⟩ := hgen1 a
      exact ⟨c a, z, hz⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      obtain ⟨v₁, z₁, h₁⟩ := hx₁
      obtain ⟨v₂, z₂, h₂⟩ := hx₂
      refine ⟨v₁ + v₂, z₁ + z₂, ?_⟩
      have h₁₂ := Ideal.add_mem _ h₁ h₂
      convert h₁₂ using 1
      rw [map_add]
      ring
    | smul r x _ hx =>
      obtain ⟨v, z, h⟩ := hx
      refine ⟨r * v, algebraMap V R r * z, ?_⟩
      have h' := Ideal.mul_mem_left _ (algebraMap V R r) h
      convert h' using 1
      rw [Algebra.smul_def, map_mul]
      ring
  obtain ⟨n, hn⟩ := hnil π
  have hπn : (φ π) ^ n ∈ (IsLocalRing.maximalIdeal V).map (algebraMap V R) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    have he : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal V).map (algebraMap V R)) (φ π) =
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal V).map (algebraMap V R))
          (φ π - algebraMap V R (c π)) := by
      rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hπ0), sub_zero]
    rw [he, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hn
  obtain ⟨S, hSdef⟩ : ∃ S : Submodule V R, S = Subalgebra.toSubmodule (Algebra.adjoin V {φ π}) ⊔
      (IsLocalRing.maximalIdeal V) • (⊤ : Submodule V R) := ⟨_, rfl⟩
  have hJS : ∀ x ∈ (IsLocalRing.maximalIdeal V).map (algebraMap V R), x ∈ S := by
    intro x hx
    rw [hSdef]
    refine Submodule.mem_sup_right ?_
    rw [Ideal.smul_top_eq_map]
    exact hx
  have hAS : ∀ x ∈ Algebra.adjoin V {φ π}, x ∈ S := by
    intro x hx
    rw [hSdef]
    exact Submodule.mem_sup_left ((Subalgebra.mem_toSubmodule _).mpr hx)
  have hstep : ∀ k : ℕ, ∀ x : R, ∃ s ∈ S, ∃ y : R, x = s + (φ π) ^ k * y := by
    intro k
    induction k with
    | zero =>
      intro x
      exact ⟨0, S.zero_mem, x, by rw [pow_zero, one_mul, zero_add]⟩
    | succ k ih =>
      intro x
      obtain ⟨s, hs, y, rfl⟩ := ih x
      obtain ⟨v, z, hvz⟩ := hdecomp y
      refine ⟨s + (φ π) ^ k * algebraMap V R v +
        (φ π) ^ k * (y - algebraMap V R v - φ π * z), ?_, z, by ring⟩
      refine S.add_mem (S.add_mem hs (hAS _ ?_)) (hJS _ (Ideal.mul_mem_left _ _ hvz))
      exact Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton V _) _)
        (Subalgebra.algebraMap_mem _ _)
  have htop : (⊤ : Submodule V R) ≤ Subalgebra.toSubmodule (Algebra.adjoin V {φ π}) ⊔
      (IsLocalRing.maximalIdeal V) • (⊤ : Submodule V R) := by
    rw [← hSdef]
    intro x _
    obtain ⟨s, hs, y, rfl⟩ := hstep n x
    exact S.add_mem hs (hJS _ (Ideal.mul_mem_right _ _ hπn))
  have hjac : IsLocalRing.maximalIdeal V ≤ Ideal.jacobson ⊥ :=
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  have hle := Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hjac htop
  rw [eq_top_iff]
  intro x _
  exact (Subalgebra.mem_toSubmodule _).mp (hle Submodule.mem_top)
end PositivityTheory.Xgn.MonogenicSeparating
