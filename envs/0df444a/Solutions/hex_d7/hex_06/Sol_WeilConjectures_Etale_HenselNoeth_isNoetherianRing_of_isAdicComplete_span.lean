-- Prove2me | solution 1 for WeilConjectures.Etale.HenselNoeth.isNoetherianRing_of_isAdicComplete_span
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:51:55.121258+00:00
-- url     : https://prove2.me/submissions/b3ce2226-b43e-4ef4-a779-4ca98b032242

import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_b4.hex_98.Def_WeilConjectures_Etale_HomogeneousInitialForms

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselNoeth.isNoetherianRing_of_isAdicComplete_span`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open MvPolynomial

namespace WeilConjectures.Etale.HenselNoeth

universe u v

section Main

variable {T : Type u} [CommRing T]

/-- A complete ring with noetherian quotient is noetherian -/
theorem _root_.solution {σ : Type u} [Finite σ] (x : σ → T)
    [IsAdicComplete (Ideal.span (Set.range x)) T]
    [IsNoetherianRing (T ⧸ Ideal.span (Set.range x))] : IsNoetherianRing T := by
  classical
  set J := Ideal.span (Set.range x) with hJdef
  refine ⟨fun 𝔞 ↦ ?_⟩
  let π : MvPolynomial σ T →+* MvPolynomial σ (T ⧸ J) := MvPolynomial.map (Ideal.Quotient.mk J)
  let Γ : Set (MvPolynomial σ (T ⧸ J)) := {P | ∃ (d : ℕ) (G : MvPolynomial σ T),
    G.IsHomogeneous d ∧ aeval x G ∈ 𝔞 ⊔ J ^ (d + 1) ∧ π G = P}
  have hfg : (Ideal.span Γ).FG := IsNoetherian.noetherian _
  obtain ⟨s, hsΓ, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Γ).mp hfg
  have hdata : ∀ P : s, ∃ (d : ℕ) (G : MvPolynomial σ T) (g : T),
      G.IsHomogeneous d ∧ π G = P ∧ g ∈ 𝔞 ∧ aeval x G - g ∈ J ^ (d + 1) := by
    intro P
    obtain ⟨d, G, hG, hmem, hπ⟩ := hsΓ P.2
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
    exact ⟨d, G, y, hG, hπ, hy, by rw [← hyz, add_sub_cancel_left]; exact hz⟩
  choose dk Gk gk hGk hπk hgk hdiff using hdata

  have KS : ∀ (d : ℕ) (y : T), y ∈ 𝔞 → y ∈ J ^ d → ∃ c : s → T,
      (∀ k, c k ∈ J ^ (d - dk k)) ∧ y - ∑ k, c k * gk k ∈ J ^ (d + 1) := by
    intro d y hya hyd
    obtain ⟨G, hG, rfl⟩ := (mem_span_pow_iff x d _).mp hyd
    have hΓ : π G ∈ Ideal.span (Set.range (fun k : s ↦ (k : MvPolynomial σ (T ⧸ J)))) := by
      rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
      change π G ∈ Submodule.span _ (s : Set _)
      rw [← hspan]
      exact Ideal.subset_span ⟨d, G, hG, Submodule.mem_sup_left hya, rfl⟩
    obtain ⟨H, hH⟩ := Ideal.mem_span_range_iff_exists_fun.mp hΓ
    have hhom : (π G).IsHomogeneous d := hG.map _
    have key : π G = ∑ k, if dk k ≤ d then
        homogeneousComponent (d - dk k) (H k) * π (Gk k) else 0 := by
      conv_lhs => rw [← homogeneousComponent_eq_self hhom, ← hH]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hπk k]
      exact homogeneousComponent_mul_of_isHomogeneous _ _ ((hGk k).map _) d
    have hlift : ∀ k : s, ∃ L : MvPolynomial σ T, L.IsHomogeneous (d - dk k) ∧
        π L = homogeneousComponent (d - dk k) (H k) := fun k ↦
      exists_lift_isHomogeneous _ Ideal.Quotient.mk_surjective _
        (homogeneousComponent_isHomogeneous _ _)
    choose L hL hπL using hlift
    refine ⟨fun k ↦ if dk k ≤ d then aeval x (L k) else 0, fun k ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact (mem_span_pow_iff x _ _).mpr ⟨L k, hL k, rfl⟩
      · exact zero_mem _
    · let E := G - ∑ k, if dk k ≤ d then L k * Gk k else 0
      have hE : E.IsHomogeneous d := by
        refine (homogeneousSubmodule σ T d).sub_mem hG
          ((homogeneousSubmodule σ T d).sum_mem fun k _ ↦ ?_)
        split_ifs with hk
        · have := (hL k).mul (hGk k)
          rwa [show d - dk k + dk k = d by omega] at this
        · exact (homogeneousSubmodule σ T d).zero_mem
      have hπE : π E = 0 := by
        simp only [E, map_sub, map_sum]
        rw [key, sub_eq_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs
        · rw [map_mul, hπL]
        · rfl
      have hEc : ∀ e, coeff e E ∈ J := fun e ↦ by
        have := congrArg (coeff e) hπE
        rw [coeff_map, coeff_zero] at this
        exact Ideal.Quotient.eq_zero_iff_mem.mp this
      have h1 := aeval_mem_pow_succ_of_coeff_mem x hE hEc
      have heq : aeval x G - ∑ k, (if dk k ≤ d then aeval x (L k) else 0) * gk k =
          aeval x E + ∑ k, (if dk k ≤ d then aeval x (L k) * (aeval x (Gk k) - gk k) else 0) := by
        simp only [E, map_sub, map_sum]
        rw [sub_add, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs
        · rw [map_mul]; ring
        · simp
      rw [heq]
      refine add_mem h1 (Ideal.sum_mem _ fun k _ ↦ ?_)
      split_ifs with hk
      · have := Ideal.mul_mem_mul ((mem_span_pow_iff x _ _).mpr ⟨L k, hL k, rfl⟩) (hdiff k)
        rwa [← pow_add, show d - dk k + (dk k + 1) = d + 1 by omega] at this
      · exact zero_mem _

  have hstep : ∀ (d : ℕ) (y : T), ∃ c : s → T, y ∈ 𝔞 → y ∈ J ^ d →
      (∀ k, c k ∈ J ^ (d - dk k)) ∧ y - ∑ k, c k * gk k ∈ J ^ (d + 1) := by
    intro d y
    by_cases h : y ∈ 𝔞 ∧ y ∈ J ^ d
    · obtain ⟨c, hc⟩ := KS d y h.1 h.2
      exact ⟨c, fun _ _ ↦ hc⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose c hc using hstep
  have hst := smul_top_pow J
  have hmem : ∀ y ∈ 𝔞, y ∈ Ideal.span (Set.range gk) := by
    intro y hy
    let seq : ℕ → T := fun n ↦ Nat.rec y (fun d yd ↦ yd - ∑ k, c d yd k * gk k) n
    have seq_succ : ∀ d, seq (d + 1) = seq d - ∑ k, c d (seq d) k * gk k := fun d ↦ rfl
    have hseq : ∀ d, seq d ∈ 𝔞 ∧ seq d ∈ J ^ d := by
      intro d
      induction d with
      | zero => exact ⟨hy, by simp⟩
      | succ d ih =>
        refine ⟨?_, ?_⟩
        · rw [seq_succ]
          exact sub_mem ih.1 (Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _ (hgk k))
        · rw [seq_succ]
          exact (hc d (seq d) ih.1 ih.2).2
    let coef : s → ℕ → T := fun k N ↦ ∑ d ∈ Finset.range N, c d (seq d) k
    have hseq_eq : ∀ N, seq N = y - ∑ k, coef k N * gk k := by
      intro N
      induction N with
      | zero => simp [coef, seq]
      | succ N ih =>
        rw [seq_succ]
        nth_rw 1 [ih]
        simp only [coef, Finset.sum_range_succ, add_mul, Finset.sum_add_distrib]
        ring
    have hcauchy : ∀ k N m, coef k (N + m) - coef k N ∈ J ^ (N - dk k) := by
      intro k N m
      simp only [coef]
      rw [Finset.sum_range_add, add_sub_cancel_left]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.pow_le_pow_right (by omega)
        ((hc _ _ (hseq _).1 (hseq _).2).1 k)
    let D := ∑ k, dk k
    have hD : ∀ k, dk k ≤ D := fun k ↦
      Finset.single_le_sum (f := dk) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    have hprec : ∀ k, ∃ Lk : T, ∀ n, coef k (n + D) - Lk ∈ J ^ n := by
      intro k
      obtain ⟨Lk, hLk⟩ := IsPrecomplete.prec (I := J) (M := T) inferInstance
        (f := fun n ↦ coef k (n + D)) (by
          intro m n hmn
          rw [SModEq.sub_mem, hst]
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
          have := hcauchy k (m + D) t
          rw [show m + t + D = m + D + t by omega] at *
          rw [← neg_sub]
          exact neg_mem (Ideal.pow_le_pow_right (by have := hD k; omega) this))
      exact ⟨Lk, fun n ↦ by have := hLk n; rwa [SModEq.sub_mem, hst] at this⟩
    choose Lc hLc using hprec
    have hzero : y - ∑ k, Lc k * gk k = 0 := by
      refine IsHausdorff.haus (I := J) inferInstance _ fun n ↦ ?_
      rw [SModEq.zero, hst]
      have heq : y - ∑ k, Lc k * gk k = seq (n + D) + ∑ k, (coef k (n + D) - Lc k) * gk k := by
        rw [hseq_eq]
        simp only [sub_mul, Finset.sum_sub_distrib]
        ring
      rw [heq]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hseq _).2)
        (Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_right _ _ (hLc k n))
    rw [sub_eq_zero] at hzero
    rw [hzero]
    exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨Lc, rfl⟩
  have : 𝔞 = Ideal.span (Set.range gk) :=
    le_antisymm hmem (Ideal.span_le.mpr (Set.range_subset_iff.mpr hgk))
  rw [this]
  exact Submodule.fg_span (Set.finite_range gk)

end Main

end WeilConjectures.Etale.HenselNoeth
end

end
