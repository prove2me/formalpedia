-- Prove2me | solution 1 for Sublemma.MO.mo_327692
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:45:43.126064+00:00
-- url     : https://prove2.me/submissions/e3513ff2-cf3a-44a9-8837-b05e63fbdfdb

import Mathlib
import Definitions.hex_4d.hex_be.Def_Sublemma_Rem_mo_327692

set_option autoImplicit false

open Problem
open PowerSeries

namespace OMA.P327692

open Problem DihedralGroup PowerSeries

def cnt (N : ℕ) (g : DihedralGroup 3) : ℕ :=
  (Finset.univ.filter fun w : Fin N → Fin 2 => (List.ofFn fun i => gen (w i)).prod = g).card

lemma gen_mul_self (a : Fin 2) : gen a * gen a = 1 := by
  unfold gen; exact sr_mul_self _

lemma step (N : ℕ) (g : DihedralGroup 3) :
    cnt (N + 1) g = cnt N (sr 0 * g) + cnt N (sr 1 * g) := by
  unfold cnt
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Fin 2)).sum_comp]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have key : ∀ (a : Fin 2) (p : DihedralGroup 3), (gen a * p = g) ↔ (p = gen a * g) := by
    intro a p
    constructor
    · rintro rfl; rw [← mul_assoc, gen_mul_self, one_mul]
    · rintro rfl; rw [← mul_assoc, gen_mul_self, one_mul]
  have g0 : gen 0 = sr 0 := by simp [gen]
  have g1 : gen 1 = sr 1 := by simp [gen]
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons]
  simp only [key]
  simp only [g0, g1]

lemma t1 : (sr 0 : DihedralGroup 3) * r 0 = sr 0 := by decide
lemma t2 : (sr 0 : DihedralGroup 3) * r 1 = sr 1 := by decide
lemma t3 : (sr 0 : DihedralGroup 3) * r 2 = sr 2 := by decide
lemma t4 : (sr 0 : DihedralGroup 3) * sr 0 = r 0 := by decide
lemma t5 : (sr 0 : DihedralGroup 3) * sr 1 = r 1 := by decide
lemma t6 : (sr 0 : DihedralGroup 3) * sr 2 = r 2 := by decide
lemma u1 : (sr 1 : DihedralGroup 3) * r 0 = sr 1 := by decide
lemma u2 : (sr 1 : DihedralGroup 3) * r 1 = sr 2 := by decide
lemma u3 : (sr 1 : DihedralGroup 3) * r 2 = sr 0 := by decide
lemma u4 : (sr 1 : DihedralGroup 3) * sr 0 = r 2 := by decide
lemma u5 : (sr 1 : DihedralGroup 3) * sr 1 = r 0 := by decide
lemma u6 : (sr 1 : DihedralGroup 3) * sr 2 = r 1 := by decide

/-- Even length statement. -/
def E (m : ℕ) : Prop :=
  ((cnt (2*m) (r 0) : ℤ) * 3 = 4^m + 2) ∧ ((cnt (2*m) (r 1) : ℤ) * 3 = 4^m - 1) ∧
  ((cnt (2*m) (r 2) : ℤ) * 3 = 4^m - 1) ∧ cnt (2*m) (sr 0) = 0 ∧ cnt (2*m) (sr 1) = 0 ∧
  cnt (2*m) (sr 2) = 0

def O (m : ℕ) : Prop :=
  cnt (2*m+1) (r 0) = 0 ∧ cnt (2*m+1) (r 1) = 0 ∧ cnt (2*m+1) (r 2) = 0 ∧
  ((cnt (2*m+1) (sr 0) : ℤ) * 3 = 2 * 4^m + 1) ∧ ((cnt (2*m+1) (sr 1) : ℤ) * 3 = 2 * 4^m + 1) ∧
  ((cnt (2*m+1) (sr 2) : ℤ) * 3 = 2 * 4^m - 2)

lemma cnt_zero_r0 : cnt 0 (r 0) = 1 := by unfold cnt; decide +kernel
lemma cnt_zero_r1 : cnt 0 (r 1) = 0 := by unfold cnt; decide +kernel
lemma cnt_zero_r2 : cnt 0 (r 2) = 0 := by unfold cnt; decide +kernel
lemma cnt_zero_s0 : cnt 0 (sr 0) = 0 := by unfold cnt; decide +kernel
lemma cnt_zero_s1 : cnt 0 (sr 1) = 0 := by unfold cnt; decide +kernel
lemma cnt_zero_s2 : cnt 0 (sr 2) = 0 := by unfold cnt; decide +kernel

lemma E0 : E 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Nat.mul_zero, cnt_zero_r0, cnt_zero_r1, cnt_zero_r2, cnt_zero_s0, cnt_zero_s1, cnt_zero_s2] <;> norm_num

lemma EO (m : ℕ) (h : E m) : O m := by
  obtain ⟨a0, a1, a2, b0, b1, b2⟩ := h
  have s := fun g => step (2*m) g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [step, t1, u1, b0, b1]
  · rw [step, t2, u2, b1, b2]
  · rw [step, t3, u3, b2, b0]
  · rw [step, t4, u4]; push_cast; omega
  · rw [step, t5, u5]; push_cast; omega
  · rw [step, t6, u6]; push_cast; omega

lemma OE (m : ℕ) (h : O m) : E (m + 1) := by
  obtain ⟨a0, a1, a2, b0, b1, b2⟩ := h
  have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  rw [E, e]
  have p : (4:ℤ)^(m+1) = 4 * 4^m := by ring
  rw [p]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [step, t1, u1]; push_cast; omega
  · rw [step, t2, u2]; push_cast; omega
  · rw [step, t3, u3]; push_cast; omega
  · rw [step, t4, u4, a0, a2]
  · rw [step, t5, u5, a1, a0]
  · rw [step, t6, u6, a2, a1]

lemma EO_all (m : ℕ) : E m ∧ O m := by
  induction m with
  | zero => exact ⟨E0, EO 0 E0⟩
  | succ m ih => exact ⟨OE m ih.2, EO _ (OE m ih.2)⟩

/-- Coefficients of the geometric series in X^2. -/
noncomputable def G (a : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then a ^ (n / 2) else 0

lemma G_mul (a : ℚ) : G a * (1 - PowerSeries.C a * PowerSeries.X ^ 2) = 1 := by
  have h : G a * (1 - PowerSeries.C a * PowerSeries.X ^ 2) =
      G a - PowerSeries.C a * (PowerSeries.X ^ 2 * G a) := by ring
  rw [h]
  ext n
  rcases n with _ | _ | n
  · simp [G]
  · rw [map_sub, coeff_C_mul, coeff_X_pow_mul']; simp [G]
  · rw [map_sub, coeff_C_mul, coeff_X_pow_mul']
    simp only [G, coeff_mk, le_add_iff_nonneg_left, zero_le, if_true, Nat.add_sub_cancel,
      coeff_one]
    by_cases hn : Even n
    · have : Even (n + 2) := by simpa [Nat.even_add] using hn
      have h2 : (n + 2) / 2 = n / 2 + 1 := by omega
      simp [hn, this, h2, pow_succ]; ring
    · have : ¬ Even (n + 2) := by simpa [Nat.even_add] using hn
      simp [hn, this]

lemma G_inv (a : ℚ) : (1 - PowerSeries.C a * PowerSeries.X ^ 2)⁻¹ = G a := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  exact G_mul a

lemma main_aux :
    (PowerSeries.mk fun N : ℕ => ((cnt N 1 : ℕ) : ℚ)) =
      PowerSeries.C (1 / 3 : ℚ) * (2 * G 1 + G 4) := by
  ext N
  rw [coeff_C_mul, map_add]
  have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  rw [h2, coeff_C_mul]
  simp only [coeff_mk, G]
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · obtain ⟨a0, -⟩ := (EO_all m).1
    have : Even (2 * m) := even_two_mul m
    have h3 : (2 * m) / 2 = m := by omega
    simp only [this, if_true, h3, one_pow, one_def, DihedralGroup.one_def]
    have : (cnt (2*m) (r 0) : ℚ) * 3 = 4^m + 2 := by exact_mod_cast a0
    have e4 : (4:ℚ)^m = 4^m := rfl
    linarith
  · obtain ⟨b0, -⟩ := (EO_all m).2
    have : ¬ Even (2 * m + 1) := by simp [Nat.even_add_one]
    simp only [this, if_false, DihedralGroup.one_def, b0]
    simp

end OMA.P327692

theorem solution :
    (PowerSeries.mk fun N : ℕ =>
        (((Finset.univ.filter fun w : Fin N → Fin 2 =>
          (List.ofFn fun i => gen (w i)).prod = 1).card : ℕ) : ℚ)) =
      PowerSeries.C (1 / 3 : ℚ) *
        (2 * (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ +
          (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹) := by
  have h1 : ((1 : PowerSeries ℚ) - (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ = OMA.P327692.G 1 := by
    have := OMA.P327692.G_inv 1
    simpa using this
  have h4 : ((1 : PowerSeries ℚ) - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ =
      OMA.P327692.G 4 := by
    have := OMA.P327692.G_inv 4
    have h : (PowerSeries.C (4 : ℚ) : PowerSeries ℚ) = 4 := map_ofNat PowerSeries.C 4
    rw [h] at this
    exact this
  rw [h1, h4]
  exact OMA.P327692.main_aux
