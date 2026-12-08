-- Prove2me | solution 1 for BOLDSelect.Balance.root_stability_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T16:42:40.837027+00:00
-- url     : https://prove2.me/submissions/01e9b044-3125-43c2-8d4c-39f60571dcb6

import Theorems.hex_0e.hex_f4.Thm_BOLDSelect_Balance_root_gamma

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma rs_wavg (a b a' b' p q p' q' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (haa : a ≤ a') (hbb : b ≤ b') :
    |(a' * p' + b' * q') / (a' + b') - (a * p + b * q) / (a + b)| ≤
      max |p' - p| |q' - q| + ((a' - a) + (b' - b)) / (a + b) * |p - q| := by
  have hab' : 0 < a' + b' := by linarith
  have e1 : (a' * p' + b' * q') / (a' + b') - (a' * p + b' * q) / (a' + b') =
      (a' * (p' - p) + b' * (q' - q)) / (a' + b') := by field_simp; ring
  have e2 : (a' * p + b' * q) / (a' + b') - (a * p + b * q) / (a + b) =
      (a' * b - a * b') * (p - q) / ((a + b) * (a' + b')) := by field_simp; ring
  have t1 : |(a' * (p' - p) + b' * (q' - q)) / (a' + b')| ≤ max |p' - p| |q' - q| := by
    rw [abs_div, abs_of_pos hab', div_le_iff₀ hab']
    have h1 : |a' * (p' - p)| ≤ a' * max |p' - p| |q' - q| := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    have h2 : |b' * (q' - q)| ≤ b' * max |p' - p| |q' - q| := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    calc |a' * (p' - p) + b' * (q' - q)| ≤ |a' * (p' - p)| + |b' * (q' - q)| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have t2 : |(a' * b - a * b') * (p - q) / ((a + b) * (a' + b'))| ≤
      ((a' - a) + (b' - b)) / (a + b) * |p - q| := by
    have hk : |a' * b - a * b'| ≤ ((a' - a) + (b' - b)) * (a' + b') := by
      have e : a' * b - a * b' = (a' - a) * b - a * (b' - b) := by ring
      rw [e, abs_le]
      constructor <;> nlinarith
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hab hab'), div_le_iff₀ (mul_pos hab hab')]
    have hpq := abs_nonneg (p - q)
    have : ((a' - a) + (b' - b)) / (a + b) * |p - q| * ((a + b) * (a' + b')) =
        ((a' - a) + (b' - b)) * (a' + b') * |p - q| := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hk hpq
  calc _ = |(a' * (p' - p) + b' * (q' - q)) / (a' + b') +
        (a' * b - a * b') * (p - q) / ((a + b) * (a' + b'))| := by rw [← e1, ← e2]; ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add t1 t2)

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ) (x y : Fin M)
    (hθx : 0 < θ x) (hθy : 0 < θ y) (hθx' : 0 < θ' x) (hθy' : 0 < θ' y)
    (hN : 0 < N x + N y) (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    |1 / root Fam N' θ' x y - 1 / root Fam N θ x y| ≤
      max |1 / θ' x - 1 / θ x| |1 / θ' y - 1 / θ y| +
        (((N' x : ℝ) - N x) * k x + ((N' y : ℝ) - N y) * k y) /
          ((N x : ℝ) * k x + (N y : ℝ) * k y) * |1 / θ x - 1 / θ y| := by
  have hN' : 0 < N' x + N' y := by omega
  rw [root_gamma Fam k hk hFam N θ x y hθx hθy hN,
    root_gamma Fam k hk hFam N' θ' x y hθx' hθy' hN']
  have hA : 0 ≤ (N x : ℝ) * k x := mul_nonneg (Nat.cast_nonneg _) (hk x).le
  have hB : 0 ≤ (N y : ℝ) * k y := mul_nonneg (Nat.cast_nonneg _) (hk y).le
  have hAB : 0 < (N x : ℝ) * k x + (N y : ℝ) * k y := by
    rcases Nat.eq_zero_or_pos (N x) with h | h
    · have hy : (0 : ℝ) < N y := by exact_mod_cast (show 0 < N y by omega)
      have := mul_pos hy (hk y); linarith
    · have hx : (0 : ℝ) < N x := by exact_mod_cast h
      have := mul_pos hx (hk x); linarith
  have hA' : (N x : ℝ) * k x ≤ (N' x : ℝ) * k x :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hNx) (hk x).le
  have hB' : (N y : ℝ) * k y ≤ (N' y : ℝ) * k y :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hNy) (hk y).le
  have hAB' : 0 < (N' x : ℝ) * k x + (N' y : ℝ) * k y := by linarith
  have inv : ∀ (A B p q : ℝ), 0 < A + B →
      1 / ((A + B) / (A / p + B / q)) = (A * (1 / p) + B * (1 / q)) / (A + B) := by
    intro A B p q h
    rw [one_div_div]; congr 1; ring
  rw [inv _ _ _ _ hAB, inv _ _ _ _ hAB']
  have := rs_wavg _ _ _ _ (1 / θ x) (1 / θ y) (1 / θ' x) (1 / θ' y) hA hB hAB hA' hB'
  have e : ((N' x : ℝ) * k x - (N x : ℝ) * k x) + ((N' y : ℝ) * k y - (N y : ℝ) * k y) =
      ((N' x : ℝ) - N x) * k x + ((N' y : ℝ) - N y) * k y := by ring
  rw [e] at this
  exact this


