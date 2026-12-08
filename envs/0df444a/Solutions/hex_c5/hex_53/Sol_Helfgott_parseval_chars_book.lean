-- Prove2me | solution 1 for Helfgott.parseval_chars_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T08:24:16.365727+00:00
-- url     : https://prove2.me/submissions/d1d236c8-a80f-4549-a878-73c956b8d48c

import Mathlib

open Finset
open scoped ArithmeticFunction.Moebius

namespace Helfgott


open Finset
open scoped ArithmeticFunction.Moebius

lemma ite_eq_left {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

lemma ite_eq_right {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

lemma dirichlet_inv_apply_unit {q : ℕ} (ψ : DirichletCharacter ℂ q) {b : ZMod q} (hb : IsUnit b) :
    ψ⁻¹ b = ψ b⁻¹ := by
  obtain ⟨u, rfl⟩ := hb
  rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]

/-- **Parseval for the characters mod `q`**: `Σ_ψ |Σ_b ψ(b) F(b)|² = φ(q) Σ_{b unit} |F(b)|²`. -/
lemma parseval_chars {q : ℕ} [NeZero q] (F : ZMod q → ℂ) :
    ∑ ψ : DirichletCharacter ℂ q, ‖∑ b, ψ b * F b‖ ^ 2 =
      q.totient * ∑ b ∈ univ.filter IsUnit, ‖F b‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have hs : ∀ (ψ : DirichletCharacter ℂ q) (b : ZMod q), (starRingEnd ℂ) (ψ b) = ψ⁻¹ b :=
    fun ψ b => MulChar.star_apply' ψ b
  simp_rw [← Complex.mul_conj', map_sum, map_mul, hs, sum_mul, mul_sum]
  -- `Σ_ψ Σ_b Σ_b' ψ(b) F(b) ψ⁻¹(b') F̄(b')`
  rw [sum_comm]
  have hinner : ∀ b : ZMod q, ∑ ψ : DirichletCharacter ℂ q, ∑ b' : ZMod q,
      ψ b * F b * (ψ⁻¹ b' * (starRingEnd ℂ) (F b')) =
      if IsUnit b then (q.totient : ℂ) * (F b * (starRingEnd ℂ) (F b)) else 0 := by
    intro b
    rw [sum_comm]
    have h1 : ∀ b' : ZMod q, ∑ ψ : DirichletCharacter ℂ q,
        ψ b * F b * (ψ⁻¹ b' * (starRingEnd ℂ) (F b')) =
        if IsUnit b' ∧ b' = b then (q.totient : ℂ) * (F b * (starRingEnd ℂ) (F b')) else 0 := by
      intro b'
      by_cases hb' : IsUnit b'
      · have h2 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb' b
        have h3 : ∑ ψ : DirichletCharacter ℂ q, ψ b * F b * (ψ⁻¹ b' * (starRingEnd ℂ) (F b')) =
            (∑ ψ : DirichletCharacter ℂ q, ψ b'⁻¹ * ψ b) * (F b * (starRingEnd ℂ) (F b')) := by
          rw [sum_mul]
          refine sum_congr rfl fun ψ _ => ?_
          rw [dirichlet_inv_apply_unit ψ hb']; ring
        rw [h3, h2]
        by_cases hbb : b' = b
        · rw [ite_eq_left hbb, ite_eq_left ⟨hb', hbb⟩]
        · rw [ite_eq_right hbb, ite_eq_right (fun h => hbb h.2), zero_mul]
      · rw [ite_eq_right (fun h => hb' h.1)]
        refine sum_eq_zero fun ψ _ => ?_
        rw [MulChar.map_nonunit _ hb']; ring
    rw [sum_congr rfl fun b' _ => h1 b']
    by_cases hb : IsUnit b
    · rw [ite_eq_left hb, Finset.sum_eq_single b]
      · rw [ite_eq_left ⟨hb, rfl⟩]
      · intro b' _ hne; rw [ite_eq_right (fun h => hne h.2)]
      · intro h; exact absurd (Finset.mem_univ b) h
    · rw [ite_eq_right hb]
      refine sum_eq_zero fun b' _ => ?_
      rw [ite_eq_right]; rintro ⟨hu, rfl⟩; exact hb hu
  rw [sum_congr rfl fun b _ => hinner b, ← sum_filter, ← mul_sum]
end Helfgott

open Helfgott

theorem solution {q : ℕ} [NeZero q] (F : ZMod q → ℂ) :
    ∑ ψ : DirichletCharacter ℂ q, ‖∑ b : ZMod q, ψ b * F b‖ ^ 2
      = (q.totient : ℝ) * ∑ b ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, ‖F b‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have hs : ∀ (ψ : DirichletCharacter ℂ q) (b : ZMod q), (starRingEnd ℂ) (ψ b) = ψ⁻¹ b :=
    fun ψ b => MulChar.star_apply' ψ b
  simp_rw [← Complex.mul_conj', map_sum, map_mul, hs, sum_mul, mul_sum]
  rw [sum_comm]
  have hinner : ∀ b : ZMod q, ∑ ψ : DirichletCharacter ℂ q, ∑ b' : ZMod q,
      ψ b * F b * (ψ⁻¹ b' * (starRingEnd ℂ) (F b')) =
      if IsUnit b then (q.totient : ℂ) * (F b * (starRingEnd ℂ) (F b)) else 0 := by
    intro b
    rw [sum_comm]
    have h1 : ∀ b' : ZMod q, ∑ ψ : DirichletCharacter ℂ q,
        ψ b * F b * (ψ⁻¹ b' * (starRingEnd ℂ) (F b')) =
        if IsUnit b' ∧ b' = b then (q.totient : ℂ) * (F b * (starRingEnd ℂ) (F b')) else 0 := by
      intro b'
      by_cases hb' : IsUnit b'
      · have h2 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb' b
        have h3 : ∑ ψ : DirichletCharacter ℂ q, ψ b * F b * (ψ⁻¹ b' * (starRingEnd ℂ) (F b')) =
            (∑ ψ : DirichletCharacter ℂ q, ψ b'⁻¹ * ψ b) * (F b * (starRingEnd ℂ) (F b')) := by
          rw [sum_mul]
          refine sum_congr rfl fun ψ _ => ?_
          rw [dirichlet_inv_apply_unit ψ hb']; ring
        rw [h3, h2]
        by_cases hbb : b' = b
        · rw [ite_eq_left hbb, ite_eq_left ⟨hb', hbb⟩]
        · rw [ite_eq_right hbb, ite_eq_right (fun h => hbb h.2), zero_mul]
      · rw [ite_eq_right (fun h => hb' h.1)]
        refine sum_eq_zero fun ψ _ => ?_
        rw [MulChar.map_nonunit _ hb']; ring
    rw [sum_congr rfl fun b' _ => h1 b']
    by_cases hb : IsUnit b
    · rw [ite_eq_left hb, Finset.sum_eq_single b]
      · rw [ite_eq_left ⟨hb, rfl⟩]
      · intro b' _ hne; rw [ite_eq_right (fun h => hne h.2)]
      · intro h; exact absurd (Finset.mem_univ b) h
    · rw [ite_eq_right hb]
      refine sum_eq_zero fun b' _ => ?_
      rw [ite_eq_right]; rintro ⟨hu, rfl⟩; exact hb hu
  rw [sum_congr rfl fun b _ => hinner b, ← sum_filter, ← mul_sum]
