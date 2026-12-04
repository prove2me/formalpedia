-- Prove2me | solution 1 for QuantumXoP.Security.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T21:41:49.504792+00:00
-- url     : https://prove2.me/submissions/ff0ed2c7-ffb7-4bc1-9e0d-eacd8a8acaeb

import Mathlib
import Definitions.hex_44.hex_34.Def_QuantumXoP_Security_Fourier

namespace XoPAux

open QuantumXoP.Security
open QAlgorithms
open scoped ComplexConjugate

variable {n : ℕ}

lemma add_self_zero (g : Fn n) : g + g = 0 := by
  have hb : ∀ b : Bool, b + b = 0 := by decide
  funext x i; simp only [Pi.add_apply, Pi.zero_apply]; exact hb _

lemma add_cancel_right (u v : Fn n) : (v + u) + u = v := by
  have hb : ∀ p q : Bool, (q + p) + p = q := by decide
  funext x i; simp only [Pi.add_apply]; exact hb _ _

lemma add_eq_zero_iff_eq (a b : Fn n) : (a + b = 0) ↔ (a = b) := by
  constructor
  · intro h; have h2 := congrArg (· + b) h; simpa [add_cancel_right, zero_add] using h2
  · intro h; subst h; exact add_self_zero a

lemma card_ne : (Fintype.card (Fn n) : ℂ) ≠ 0 := by
  have h : 0 < Fintype.card (Fn n) := Fintype.card_pos
  exact_mod_cast h.ne'

lemma dotBits_add (a x y : Qubits n) : dotBits a (x + y) = dotBits a x + dotBits a y := by
  simp only [dotBits, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  simp only [Pi.add_apply]; cases a k <;> cases x k <;> cases y k <;> decide

lemma dotBits_add_left (a b x : Qubits n) : dotBits (a + b) x = dotBits a x + dotBits b x := by
  simp only [dotBits, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  simp only [Pi.add_apply]; cases a k <;> cases b k <;> cases x k <;> decide

lemma chiStr_add (a x y : Qubits n) : chiStr a (x + y) = chiStr a x * chiStr a y := by
  simp only [chiStr, dotBits_add]
  cases dotBits a x <;> cases dotBits a y <;>
    simp only [show (true + true : Bool) = false from rfl, show (true + false : Bool) = true from rfl,
      show (false + true : Bool) = true from rfl, show (false + false : Bool) = false from rfl,
      if_true, if_false, Bool.false_eq_true] <;> norm_num

lemma chiStr_add_left (a b x : Qubits n) : chiStr (a + b) x = chiStr a x * chiStr b x := by
  simp only [chiStr, dotBits_add_left]
  cases dotBits a x <;> cases dotBits b x <;>
    simp only [show (true + true : Bool) = false from rfl, show (true + false : Bool) = true from rfl,
      show (false + true : Bool) = true from rfl, show (false + false : Bool) = false from rfl,
      if_true, if_false, Bool.false_eq_true] <;> norm_num

lemma chi_add (γ f g : Fn n) : chi γ (f + g) = chi γ f * chi γ g := by
  simp only [chi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro x _
  simp only [Pi.add_apply]; exact chiStr_add (γ x) (f x) (g x)

lemma chi_conj (γ f : Fn n) : conj (chi γ f) = chi γ f := by
  simp only [chi, map_prod]
  apply Finset.prod_congr rfl; intro x _
  simp only [chiStr]; cases dotBits (γ x) (f x) <;> simp

lemma dotBits_zero (c : Qubits n) : dotBits c 0 = false := by
  simp only [dotBits]
  exact Finset.sum_eq_zero (fun x _ => by cases c x <;> rfl)

lemma char_sum_single (y : Qubits n) :
    (∑ c : Qubits n, chiStr c y) = if y = 0 then (Fintype.card (Qubits n) : ℂ) else 0 := by
  by_cases hy : y = 0
  · subst hy
    simp only [chiStr, dotBits_zero, Bool.false_eq_true, if_false, if_true]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [if_neg hy]
    obtain ⟨k, hk⟩ : ∃ k, y k = true := by
      by_contra hcon; push_neg at hcon
      refine hy (funext fun k => ?_)
      cases hyk : y k with
      | false => rfl
      | true => exact absurd hyk (hcon k)
    set e : Qubits n := Pi.single k true with he
    have hey : dotBits e y = true := by
      simp only [dotBits]
      rw [Finset.sum_eq_single k]
      · rw [he, Pi.single_eq_same]; simpa using hk
      · intro j _ hj; rw [he, Pi.single_eq_of_ne hj]; simp
      · intro h; exact absurd (Finset.mem_univ k) h
    have hce : ∀ c : Qubits n, chiStr (c + e) y = - chiStr c y := by
      intro c; rw [chiStr_add_left]
      have : chiStr e y = -1 := by rw [chiStr, if_pos hey]
      rw [this, mul_neg_one]
    have key : (∑ c : Qubits n, chiStr c y) = - ∑ c : Qubits n, chiStr c y := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight e) (fun c => chiStr c y)]
      simp only [Equiv.coe_addRight, hce, Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * (∑ c : Qubits n, chiStr c y) = 0 := by linear_combination key
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma card_Fn : Fintype.card (Fn n) = Fintype.card (Qubits n) ^ Fintype.card (Qubits n) := by
  simp [Fn, Fintype.card_fun]

lemma chi_orth (h : Fn n) :
    (∑ γ : Fn n, chi γ h) = if h = 0 then (Fintype.card (Fn n) : ℂ) else 0 := by
  have hfact : (∑ γ : Fn n, chi γ h) = ∏ x : Qubits n, ∑ c : Qubits n, chiStr c (h x) := by
    simp only [chi]
    rw [Finset.prod_univ_sum]
    rw [← Fintype.piFinset_univ]
  simp only [hfact, char_sum_single]
  by_cases hh : h = 0
  · subst hh
    simp only [Pi.zero_apply, if_pos rfl, if_true]
    rw [Finset.prod_const, Finset.card_univ, card_Fn]
    push_cast
    ring
  · rw [if_neg hh]
    obtain ⟨x0, hx0⟩ : ∃ x, h x ≠ 0 := by
      by_contra hcon; push_neg at hcon; exact hh (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ x0) (if_neg hx0)

end XoPAux

open QuantumXoP.Security

open QAlgorithms
open scoped ComplexConjugate

theorem solution {n : ℕ} (H : Fn n → ℂ) :
    (∀ f : Fn n, H f = ∑ γ : Fn n, fourierCoeff H γ * chi γ f) ∧
    (∀ γ : Fn n, fourierCoeff H γ =
      ((Fintype.card (Fn n) : ℂ))⁻¹ * ∑ f : Fn n, conj (chi γ f) * H f) := by
  refine ⟨?_, ?_⟩
  · intro f
    symm
    have orth : ∀ f' : Fn n, (∑ γ : Fn n, conj (chi γ f') * chi γ f)
        = if f' = f then (Fintype.card (Fn n) : ℂ) else 0 := by
      intro f'
      have hterm : ∀ γ : Fn n, conj (chi γ f') * chi γ f = chi γ (f' + f) := by
        intro γ; rw [XoPAux.chi_conj, ← XoPAux.chi_add]
      simp only [hterm, XoPAux.chi_orth, XoPAux.add_eq_zero_iff_eq]
    have expand : (∑ γ : Fn n, fourierCoeff H γ * chi γ f)
        = ∑ γ : Fn n, ∑ f' : Fn n,
            (Fintype.card (Fn n) : ℂ)⁻¹ * (conj (chi γ f') * H f') * chi γ f := by
      apply Finset.sum_congr rfl; intro γ _
      unfold QuantumXoP.Security.fourierCoeff QuantumXoP.Security.innerF
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [expand, Finset.sum_comm]
    have refac : ∀ f' : Fn n,
        (∑ γ : Fn n, (Fintype.card (Fn n) : ℂ)⁻¹ * (conj (chi γ f') * H f') * chi γ f)
        = (Fintype.card (Fn n) : ℂ)⁻¹ * H f' * (∑ γ : Fn n, conj (chi γ f') * chi γ f) := by
      intro f'; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro γ _; ring
    simp only [refac, orth]
    rw [Finset.sum_eq_single f]
    · rw [if_pos rfl]; field_simp [XoPAux.card_ne]
    · intro f'' _ hf''; rw [if_neg hf'', mul_zero]
    · intro h; exact absurd (Finset.mem_univ f) h
  · intro γ
    rfl
