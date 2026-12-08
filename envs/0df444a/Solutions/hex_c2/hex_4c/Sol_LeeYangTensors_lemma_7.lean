-- Prove2me | solution 1 for LeeYangTensors.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T12:47:04.805496+00:00
-- url     : https://prove2.me/submissions/bc559d39-cfc9-4664-b280-0dc8a4b9caea

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit

open Finset ComplexConjugate

namespace LeeYangTensors

/-- Disk automorphism inequality: `|w + u| < |1 + w̄ u|` for `|w|, |u| < 1`. -/
lemma ly_mob (w u : ℂ) (hw : ‖w‖ < 1) (hu : ‖u‖ < 1) : ‖w + u‖ < ‖1 + conj w * u‖ := by
  have hw2 : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hu2 : Complex.normSq u < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
  have key : Complex.normSq (w + u) < Complex.normSq (1 + conj w * u) := by
    have e : Complex.normSq (1 + conj w * u) - Complex.normSq (w + u) =
        (1 - Complex.normSq w) * (1 - Complex.normSq u) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
      ring
    have : 0 < (1 - Complex.normSq w) * (1 - Complex.normSq u) :=
      mul_pos (by linarith) (by linarith)
    linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at key
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 key

lemma ly_fin2 (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

/-- `∑_x ∏_a G a (x a) = ∏_a (G a 0 + G a 1)`. -/
lemma ly_sum_prod {n : ℕ} (G : Fin n → Fin 2 → ℂ) :
    ∑ x : Fin n → Fin 2, ∏ a, G a (x a) = ∏ a, (G a 0 + G a 1) := by
  rw [← Fintype.prod_sum]
  simp [Fin.sum_univ_two]

/-- The generating polynomial of `opTensor (lemma7Operator z)` factorizes. -/
lemma ly_gen (n : ℕ) (z : Fin n → ℂ) (z' : Fin (n + n) → ℂ) :
    genPoly (opTensor (lemma7Operator z)) z' =
      (∏ a, (1 + conj (z a) * z' (Fin.castAdd n a))) * (∏ a, (1 + z a * z' (Fin.natAdd n a))) -
      (∏ a, (z a + z' (Fin.castAdd n a))) * (∏ a, (conj (z a) + z' (Fin.natAdd n a))) := by
  unfold genPoly opTensor
  rw [← (Fin.appendEquiv n n).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.appendEquiv_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    lemma7Operator, Matrix.of_apply, prodKet, flipBits, map_prod, apply_ite conj, map_one,
    Complex.conj_conj]
  -- rewrite each summand as a difference of two factorized products
  have hterm : ∀ x y : Fin n → Fin 2,
      ((∏ a, if x a = 1 then conj (z a) else 1) * ∏ a, (if y a = 1 then z a else 1) -
        (∏ a, if (if x a = 0 then (1 : Fin 2) else 0) = 1 then z a else 1) *
          ∏ a, (if (if y a = 0 then (1 : Fin 2) else 0) = 1 then conj (z a) else 1)) *
        ((∏ a, if x a = 1 then z' (Fin.castAdd n a) else 1) *
          ∏ a, (if y a = 1 then z' (Fin.natAdd n a) else 1)) =
      (∏ a, (if x a = 1 then conj (z a) * z' (Fin.castAdd n a) else 1)) *
          (∏ a, (if y a = 1 then z a * z' (Fin.natAdd n a) else 1)) -
        (∏ a, (if x a = 1 then z' (Fin.castAdd n a) else z a)) *
          (∏ a, (if y a = 1 then z' (Fin.natAdd n a) else conj (z a))) := by
    intro x y
    have p1 : (∏ a, if x a = 1 then conj (z a) * z' (Fin.castAdd n a) else 1) =
        (∏ a, if x a = 1 then conj (z a) else 1) *
          ∏ a, (if x a = 1 then z' (Fin.castAdd n a) else 1) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl (fun a _ => ?_)
      split_ifs <;> simp
    have p2 : (∏ a, if y a = 1 then z a * z' (Fin.natAdd n a) else 1) =
        (∏ a, if y a = 1 then z a else 1) *
          ∏ a, (if y a = 1 then z' (Fin.natAdd n a) else 1) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl (fun a _ => ?_)
      split_ifs <;> simp
    have p3 : (∏ a, if x a = 1 then z' (Fin.castAdd n a) else z a) =
        (∏ a, if (if x a = 0 then (1 : Fin 2) else 0) = 1 then z a else 1) *
          ∏ a, (if x a = 1 then z' (Fin.castAdd n a) else 1) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl (fun a _ => ?_)
      rcases ly_fin2 (x a) with h | h <;> simp [h]
    have p4 : (∏ a, if y a = 1 then z' (Fin.natAdd n a) else conj (z a)) =
        (∏ a, if (if y a = 0 then (1 : Fin 2) else 0) = 1 then conj (z a) else 1) *
          ∏ a, (if y a = 1 then z' (Fin.natAdd n a) else 1) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl (fun a _ => ?_)
      rcases ly_fin2 (y a) with h | h <;> simp [h]
    rw [p1, p2, p3, p4]; ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul_sum]
  have g1 := ly_sum_prod (fun a b => if b = 1 then conj (z a) * z' (Fin.castAdd n a) else 1)
  have g2 := ly_sum_prod (fun a b => if b = 1 then z a * z' (Fin.natAdd n a) else 1)
  have g3 := ly_sum_prod (fun a b => if b = 1 then z' (Fin.castAdd n a) else z a)
  have g4 := ly_sum_prod (fun a b => if b = 1 then z' (Fin.natAdd n a) else conj (z a))
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  simp only [h01, if_false, if_true] at g1 g2 g3 g4
  rw [g1, g2, g3, g4]

theorem ly_lemma_7 {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (hz : ∀ a, ‖z a‖ < 1) :
    IsLY 1 (opTensor (lemma7Operator z)) := by
  refine ⟨one_pos, fun _ => one_pos, fun z' hz' => ?_⟩
  rw [ly_gen]
  set A : Fin n → ℂ := fun a =>
    (1 + conj (z a) * z' (Fin.castAdd n a)) * (1 + z a * z' (Fin.natAdd n a)) with hA
  set B : Fin n → ℂ := fun a =>
    (z a + z' (Fin.castAdd n a)) * (conj (z a) + z' (Fin.natAdd n a)) with hB
  have eA : (∏ a, (1 + conj (z a) * z' (Fin.castAdd n a))) * (∏ a, (1 + z a * z' (Fin.natAdd n a)))
      = ∏ a, A a := by rw [← Finset.prod_mul_distrib]
  have eB : (∏ a, (z a + z' (Fin.castAdd n a))) * (∏ a, (conj (z a) + z' (Fin.natAdd n a)))
      = ∏ a, B a := by rw [← Finset.prod_mul_distrib]
  rw [eA, eB]
  have hlt : ∀ a, ‖B a‖ < ‖A a‖ := by
    intro a
    have m1 := ly_mob (z a) (z' (Fin.castAdd n a)) (hz a) (hz' _)
    have m2 := ly_mob (conj (z a)) (z' (Fin.natAdd n a)) (by rw [RCLike.norm_conj]; exact hz a)
      (hz' _)
    rw [Complex.conj_conj] at m2
    simp only [hA, hB, norm_mul]
    exact mul_lt_mul'' m1 m2 (norm_nonneg _) (norm_nonneg _)
  have hApos : ∀ a, 0 < ‖A a‖ := fun a => lt_of_le_of_lt (norm_nonneg _) (hlt a)
  have hprod : ‖∏ a, B a‖ < ‖∏ a, A a‖ := by
    rw [norm_prod, norm_prod]
    by_cases h0 : ∃ a, B a = 0
    · obtain ⟨a, ha⟩ := h0
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rw [ha, norm_zero])]
      exact Finset.prod_pos (fun a _ => hApos a)
    · push Not at h0
      exact Finset.prod_lt_prod_of_nonempty (fun a _ => norm_pos_iff.2 (h0 a))
        (fun a _ => hlt a) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  intro heq
  rw [sub_eq_zero] at heq
  rw [heq] at hprod
  exact lt_irrefl _ hprod

end LeeYangTensors

theorem solution {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (hz : ∀ a, ‖z a‖ < 1) :
    LeeYangTensors.IsLY 1 (LeeYangTensors.opTensor (LeeYangTensors.lemma7Operator z)) :=
  LeeYangTensors.ly_lemma_7 hn z hz
