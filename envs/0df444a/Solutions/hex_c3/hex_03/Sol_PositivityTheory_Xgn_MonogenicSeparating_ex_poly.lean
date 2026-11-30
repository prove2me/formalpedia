-- Prove2me | solution 1 for PositivityTheory.Xgn.MonogenicSeparating.ex_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:24:00.075974+00:00
-- url     : https://prove2.me/submissions/efd5e25e-71b3-4acd-86f6-a4198f298cd5

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsMonogenicSeparating
import Theorems.hex_2d.hex_53.Thm_PositivityTheory_Xgn_MonogenicSeparating_sep_poly
import Theorems.hex_bd.hex_8b.Thm_PositivityTheory_Xgn_MonogenicSeparating_ex_unif
import Theorems.hex_f4.hex_f8.Thm_PositivityTheory_Xgn_MonogenicSeparating_adjoin_top
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField
namespace PositivityTheory.Xgn.MonogenicSeparating
open Polynomial TensorProduct
private theorem exists_finite_subalgebra_pi_of_ringHom_lemma_2 {O V S : Type} [CommRing O] [Module.Finite ℤ O]
    [CommRing V] (F : O →+* (S → V)) :
    ∃ R : Subalgebra V (S → V), Module.Finite V R ∧ (∀ a, F a ∈ R) ∧
      ∀ x ∈ R, x ∈ Submodule.span V (Set.range F) := by
  let L : V ⊗[ℤ] O →ₐ[V] (S → V) :=
    Algebra.TensorProduct.lift (Algebra.ofId V (S → V)) F.toIntAlgHom (fun _ _ => Commute.all _ _)
  refine ⟨L.range, Module.Finite.of_surjective L.rangeRestrict.toLinearMap
    L.rangeRestrict_surjective, fun a => (AlgHom.mem_range L).mpr ⟨1 ⊗ₜ[ℤ] a, ?_⟩, ?_⟩
  · simp only [L]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    all_goals rfl
  · intro x hx
    obtain ⟨t, rfl⟩ := (AlgHom.mem_range L).mp hx
    clear hx
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | tmul v a =>
      simp only [L]
      rw [Algebra.TensorProduct.lift_tmul]
      show algebraMap V (S → V) v * F a ∈ _
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ v (Submodule.subset_span ⟨a, rfl⟩)
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add]
      exact Submodule.add_mem _ h₁ h₂
end PositivityTheory.Xgn.MonogenicSeparating
end

set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MonogenicSeparating
open Polynomial TensorProduct
namespace PositivityTheory.Xgn.MonogenicSeparating
theorem _root_.solution (E : Type) [Field E] [NumberField E] (V : Type) [CommRing V] [IsLocalRing V]
    (S : Type) [Fintype S] (e : S → (𝓞 E →+* V)) (c : 𝓞 E →+* V)
    (hS : ∀ s a, ¬ IsUnit (e s a - c a)) :
    ∃ π : 𝓞 E, ∀ a : 𝓞 E, ∃ g : V[X], ∀ s, e s a = g.eval (e s π) := by
  have hP : ((IsLocalRing.maximalIdeal V).comap c).IsPrime := Ideal.comap_isPrime c _
  obtain ⟨π, hπP, hπ⟩ := PositivityTheory.Xgn.MonogenicSeparating.ex_unif E _ hP
  obtain ⟨R, hRfin, hFR, hRspan⟩ := exists_finite_subalgebra_pi_of_ringHom_lemma_2 (Pi.ringHom e)
  haveI := hRfin
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝓞 E →+* R, ∀ a s, (φ a : S → V) s = e s a :=
    ⟨(Pi.ringHom e).codRestrict R hFR, fun a s => rfl⟩
  have hgen : Submodule.span V (Set.range φ) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have key : ∀ y (hy : y ∈ Submodule.span V (Set.range (Pi.ringHom e))),
        ∃ h : y ∈ R, (⟨y, h⟩ : R) ∈ Submodule.span V (Set.range φ) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        exact ⟨hFR a, Submodule.subset_span ⟨a, Subtype.ext (funext fun s => hφ a s)⟩⟩
      | zero => exact ⟨R.zero_mem, Submodule.zero_mem _⟩
      | add y₁ y₂ _ _ h₁ h₂ =>
        obtain ⟨m₁, s₁⟩ := h₁
        obtain ⟨m₂, s₂⟩ := h₂
        exact ⟨R.add_mem m₁ m₂, Submodule.add_mem _ s₁ s₂⟩
      | smul r y _ h =>
        obtain ⟨m, s⟩ := h
        exact ⟨R.smul_mem m r, Submodule.smul_mem _ r s⟩
    obtain ⟨_, h⟩ := key x (hRspan x hx)
    exact h
  have hprod : ∀ a, ∏ s', (φ a - algebraMap V R (e s' a)) = 0 := by
    intro a
    apply Subtype.ext
    funext s
    rw [SubmonoidClass.coe_finset_prod, Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hφ])
  have hnil : ∀ a, ∃ n, (φ a - algebraMap V R (c a)) ^ n ∈
      (IsLocalRing.maximalIdeal V).map (algebraMap V R) := by
    intro a
    refine ⟨Fintype.card S, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Finset.card_univ, ← Finset.prod_const, map_prod,
      ← map_zero (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal V).map (algebraMap V R))),
      ← hprod a, map_prod]
    apply Finset.prod_congr rfl
    intro s _
    rw [Ideal.Quotient.eq]
    have hd : φ a - algebraMap V R (c a) - (φ a - algebraMap V R (e s a)) =
        algebraMap V R (e s a - c a) := by
      rw [map_sub]
      ring
    rw [hd]
    apply Ideal.mem_map_of_mem
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact hS s a
  have hadj := PositivityTheory.Xgn.MonogenicSeparating.adjoin_top c φ hgen π
    (Ideal.mem_comap.mp hπP) (fun a => PositivityTheory.Xgn.MonogenicSeparating.sep_poly E _ hP a)
    hπ hnil
  refine ⟨π, fun a => ?_⟩
  have ha : φ a ∈ Algebra.adjoin V {φ π} := by
    rw [hadj]
    exact Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨g, hg⟩ := (AlgHom.mem_range _).mp ha
  refine ⟨g, fun s => ?_⟩
  have key := Polynomial.aeval_algHom_apply ((Pi.evalAlgHom V (fun _ : S => V) s).comp R.val)
    (φ π) g
  rw [hg] at key
  simp only [AlgHom.comp_apply, Subalgebra.coe_val, Pi.evalAlgHom_apply, hφ,
    Polynomial.coe_aeval_eq_eval] at key
  exact key.symm
end PositivityTheory.Xgn.MonogenicSeparating
