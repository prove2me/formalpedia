-- Prove2me | solution 1 for RegretMatching.Main.step_M6
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:03:31.652371+00:00
-- url     : https://prove2.me/submissions/374c9cfb-4c6f-4347-bcfe-15326d946832

import Mathlib
import Definitions.hex_59.hex_e8.Def_RegretMatching_Main_Setting
import Theorems.hex_23.hex_7d.Thm_RegretMatching_Main_piMat_stochastic_diag_pos

open RegretMatching.Main Finset

private lemma product_power {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (T : (i : ι) → Matrix (S i) (S i) ℝ) (w : ℕ) (hw : 1 ≤ w)
    (x y : ∀ i, S i) :
    ((Matrix.of (fun a b : (∀ i, S i) => ∏ i, T i (a i) (b i))) ^ w) x y =
      ∏ i, (T i ^ w) (x i) (y i) := by
  classical
  let J : Matrix (∀ i, S i) (∀ i, S i) ℝ := fun a b => ∏ i, T i (a i) (b i)
  change (J ^ w) x y = _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show w ≠ 0 by omega)
  induction n generalizing x y with
  | zero =>
    simpa only [Nat.succ_eq_add_one, Nat.zero_add, pow_one] using
      (show J x y = ∏ i, T i (x i) (y i) from rfl)
  | succ n ih =>
    have rect (f : (i : ι) → S i → ℝ) :
        (∏ i, ∑ a, f i a) = ∑ z : (∀ i, S i), ∏ i, f i (z i) := by
      first | exact Fintype.prod_sum _ | exact Finset.prod_univ_sum _ | exact Finset.prod_univ_sum _ _ | exact?
    rw [pow_succ, Matrix.mul_apply]
    calc
      _ = ∑ z : (∀ i, S i), ∏ i, ((T i ^ (n + 1)) (x i) (z i) * T i (z i) (y i)) := by
        apply Finset.sum_congr rfl
        intro z _
        have hprev : (J ^ (n + 1)) x z = ∏ l, (T l ^ (n + 1)) (x l) (z l) := by
          first | exact ih (by omega) x z | exact ih x z (by omega) | exact ih x z
        rw [hprev]
        exact (Finset.prod_mul_distrib).symm
      _ = ∏ i, ∑ a, ((T i ^ (n + 1)) (x i) a * T i a (y i)) :=
        (rect (fun i a => (T i ^ (n + 1)) (x i) a * T i a (y i))).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        rw [pow_succ (T i) (n + 1), Matrix.mul_apply]

private lemma row_power {A : Type} [Fintype A] [DecidableEq A]
    (T : Matrix A A ℝ) (hT : ∀ a, ∑ b, T a b = 1) (n : ℕ) (a : A) :
    ∑ b, (T ^ n) a b = 1 := by
  classical
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, hT, mul_one] using ih

theorem solution
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (M : ι → ℝ) (hM : ∀ i s, |u i s| ≤ M i)
    (μ : ℝ) (hμ : ∀ i, 2 * M i * ((Fintype.card (S i) : ℝ) - 1) < μ)
    (i : ι) (t w : ℕ) (ht : 1 ≤ t) (hw : 1 ≤ w) (h : Fin t → (∀ i, S i)) (j : S i)
    (s : ∀ i, S i) :
    alphaHat u μ h (h ⟨t - 1, by omega⟩) i w j s
      = (∑ k : S i, shatProb u μ h (h ⟨t - 1, by omega⟩) w (Function.update s i k))
        * ((PiMat u μ h i ^ (w + 1) - PiMat u μ h i ^ w) (h ⟨t - 1, by omega⟩ i) j) := by
  classical
  let T := PiMat u μ h
  let x := h ⟨t - 1, by omega⟩
  let C := ∏ l ∈ Finset.univ.erase i, (T l ^ w) (x l) (s l)
  have mass (k : S i) : shatProb u μ h x w (Function.update s i k) =
      (T i ^ w) (x i) k * C := by
    rw [show shatProb u μ h x w (Function.update s i k) = _ from
      product_power T w hw x (Function.update s i k)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
  have hT (a : S i) : ∑ b, T i a b = 1 :=
    ((piMat_stochastic_diag_pos u M hM μ hμ i ht h).1 a).2
  change (∑ k, T i k j * shatProb u μ h x w (Function.update s i k)) -
    shatProb u μ h x w (Function.update s i j) =
    (∑ k, shatProb u μ h x w (Function.update s i k)) *
      (((T i) ^ (w + 1) - (T i) ^ w) (x i) j)
  simp only [mass, ← mul_assoc, ← Finset.sum_mul, row_power (T i) hT, one_mul,
    Matrix.sub_apply, pow_succ (T i) w, Matrix.mul_apply]
  have flip : (∑ k, T i k j * (T i ^ w) (x i) k) =
      ∑ k, (T i ^ w) (x i) k * T i k j := by
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  rw [flip]
  ring
