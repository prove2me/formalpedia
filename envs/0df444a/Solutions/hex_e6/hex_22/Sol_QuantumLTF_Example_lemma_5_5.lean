-- Prove2me | solution 1 for QuantumLTF.Example.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:16:14.643031+00:00
-- url     : https://prove2.me/submissions/fedfe411-307f-489e-ac2d-6e888aee7665

import Mathlib
import Definitions.hex_2a.hex_83.Def_QuantumLTF_Example_LowerModel
import Theorems.hex_33.hex_22.Thm_QuantumLTF_Membership_lemma_2_1

open QuantumLTF.Example QuantumLTF.Membership

private theorem hw_zero {m : ℕ} (ε : ℝ) (z : SignString m) :
    hardWeight m ε z 0 = Real.sqrt (1 - (4 * Real.pi * ε) ^ 2) := rfl

private theorem hw_succ {m : ℕ} (ε : ℝ) (z : SignString m) (i : Fin m) :
    hardWeight m ε z i.succ = (4 * Real.pi * ε) / Real.sqrt m * signValue (z i) := rfl

private theorem hw_norm {m : ℕ} (hm : 1 ≤ m) (ε : ℝ) (hr0 : 0 ≤ 4 * Real.pi * ε)
    (hr1 : 4 * Real.pi * ε ≤ 1) (z : SignString m) :
    ‖hardWeight m ε z‖ = 1 := by
  let r : ℝ := 4 * Real.pi * ε
  have hrad : 0 ≤ 1 - r ^ 2 := by
    change 0 ≤ 1 - (4 * Real.pi * ε) ^ 2
    nlinarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have sign_sq (b : Bool) : signValue b ^ 2 = 1 := by cases b <;> norm_num [signValue]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_succ]
  simp only [hw_zero, hw_succ, Real.norm_eq_abs, sq_abs]
  change (Real.sqrt (1 - r ^ 2)) ^ 2 +
    (∑ i : Fin m, (r / Real.sqrt m * signValue (z i)) ^ 2) = 1
  rw [Real.sq_sqrt hrad]
  have term (i : Fin m) : (r / Real.sqrt m * signValue (z i)) ^ 2 = r ^ 2 / m := by
    rw [mul_pow, sign_sq, mul_one, div_pow, Real.sq_sqrt hm_pos.le]
  simp_rw [term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_pos.ne'] <;> ring

private theorem hw_flip_norm {m : ℕ} (ε : ℝ) (hr0 : 0 ≤ 4 * Real.pi * ε)
    (z : SignString m) (i : Fin m) :
    ‖hardWeight m ε z - hardWeight m ε (Function.update z i (!(z i)))‖ =
      2 * (4 * Real.pi * ε) / Real.sqrt m := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_succ]
  simp only [PiLp.sub_apply, hw_zero, hw_succ, Real.norm_eq_abs, sq_abs, sub_self,
    zero_pow two_ne_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp only [Function.update_self]
    have hdiff : (signValue (z i) - signValue (!(z i))) ^ 2 = 4 := by
      cases z i <;> norm_num [signValue]
    let a : ℝ := (4 * Real.pi * ε) / Real.sqrt m
    calc
      _ = a ^ 2 * (signValue (z i) - signValue (!(z i))) ^ 2 := by dsimp [a]; ring
      _ = a ^ 2 * 4 := by rw [hdiff]
      _ = _ := by dsimp [a]; ring
  · intro j _ hji
    simp [Function.update_of_ne hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem solution :
    ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (8 * Real.pi) →
      ∀ z : SignString m, ∀ i : Fin m,
        disagree (ltf (hardWeight m ε z) 0)
          (ltf (hardWeight m ε (Function.update z i (!(z i)))) 0) ≤
            4 * Real.pi * ε / Real.sqrt m := by
  intro m hm ε hε0 hε1 z i
  have hr0 : 0 ≤ 4 * Real.pi * ε := by positivity
  have hr1 : 4 * Real.pi * ε ≤ 1 := calc
    4 * Real.pi * ε ≤ 4 * Real.pi * (1 / (8 * Real.pi)) := by gcongr
    _ = 1 / 2 := by field_simp [Real.pi_ne_zero] <;> ring
    _ ≤ 1 := by norm_num
  have hb := (lemma_2_1 _ _ (hw_norm hm ε hr0 hr1 z)
    (hw_norm hm ε hr0 hr1 (Function.update z i (!(z i)))) 0 0).1
  rw [sub_zero, abs_zero, zero_div, add_zero, hw_flip_norm ε hr0 z i] at hb
  calc
    _ ≤ 2 * (4 * Real.pi * ε) / Real.sqrt m / 2 := hb
    _ = _ := by ring
