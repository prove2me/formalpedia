-- Prove2me | solution 1 for QuantumSepPoly.Frobenius.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:46.538158+00:00
-- url     : https://prove2.me/submissions/165d38d2-43f3-4ae8-a861-52e85a8ae067

import Definitions.hex_ac.hex_57.Def_QuantumSepPoly_Frobenius_Quartic
import Mathlib.Tactic

set_option autoImplicit false
open scoped BigOperators
open QuantumSepPoly.Frobenius

private lemma amplitude_nonneg {d : ℕ} (hd : 0 < d) {κ : ℝ}
    {x : Vec d} (hx : AmplitudeBound κ x) : 0 ≤ κ :=
  (norm_nonneg (x ⟨0, hd⟩)).trans (hx ⟨0, hd⟩)

private lemma entry_nonneg {d : ℕ} (M : Bip d) : 0 ≤ maxEntry M := by
  unfold maxEntry
  rw [Finset.le_sup'_iff]
  exact ⟨none, Finset.mem_univ _, le_rfl⟩

private lemma entry_le {d : ℕ} (M : Bip d) (i j : Fin d × Fin d) :
    ‖M i j‖ ≤ maxEntry M := by
  unfold maxEntry
  rw [Finset.le_sup'_iff]
  exact ⟨some (i,j), Finset.mem_univ _, le_rfl⟩

private lemma tensor_bound {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    {x y : Vec d} (hx : AmplitudeBound κ x) (hy : AmplitudeBound κ y)
    (i : Fin d × Fin d) : ‖tensorVec x y i‖ ≤ κ ^ 2 := by
  dsimp [tensorVec]
  rw [norm_mul, pow_two]
  exact mul_le_mul (hx i.1) (hy i.2) (norm_nonneg _) hκ

private lemma tensor_difference {d : ℕ} {κ ε : ℝ} (hκ : 0 ≤ κ)
    {x y w z : Vec d} (hy : AmplitudeBound κ y) (hw : AmplitudeBound κ w)
    (hxw : CloseCoordinates ε x w) (hyz : CloseCoordinates ε y z)
    (i : Fin d × Fin d) : ‖tensorVec x y i - tensorVec w z i‖ ≤ 2 * κ * ε := by
  change ‖x i.1 * y i.2 - w i.1 * z i.2‖ ≤ _
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hxw i.1)
  calc
    ‖x i.1 * y i.2 - w i.1 * z i.2‖ =
        ‖(x i.1 - w i.1) * y i.2 + w i.1 * (y i.2 - z i.2)‖ := by congr 1; ring
    _ ≤ ‖(x i.1 - w i.1) * y i.2‖ + ‖w i.1 * (y i.2 - z i.2)‖ := norm_add_le _ _
    _ = ‖x i.1 - w i.1‖ * ‖y i.2‖ + ‖w i.1‖ * ‖y i.2 - z i.2‖ := by simp only [norm_mul]
    _ ≤ ε * κ + κ * ε := add_le_add
        (mul_le_mul (hxw i.1) (hy i.2) (norm_nonneg _) hε)
        (mul_le_mul (hw i.1) (hyz i.2) (norm_nonneg _) hκ)
    _ = 2 * κ * ε := by ring

private lemma quadratic_entry_difference {d : ℕ} (M : Bip d) {κ ε : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) {x y w z : Vec d}
    (hx : AmplitudeBound κ x) (hy : AmplitudeBound κ y)
    (hw : AmplitudeBound κ w) (hz : AmplitudeBound κ z)
    (hxw : CloseCoordinates ε x w) (hyz : CloseCoordinates ε y z)
    (i j : Fin d × Fin d) :
    ‖star (tensorVec x y i) * M i j * tensorVec x y j -
      star (tensorVec w z i) * M i j * tensorVec w z j‖ ≤
      4 * maxEntry M * κ ^ 3 * ε := by
  have hm := entry_nonneg M
  have hi := tensor_difference hκ hy hw hxw hyz i
  have hj := tensor_difference hκ hy hw hxw hyz j
  have hix := tensor_bound hκ hx hy i
  have hjx := tensor_bound hκ hx hy j
  have hiw := tensor_bound hκ hw hz i
  have hjw := tensor_bound hκ hw hz j
  calc
    ‖star (tensorVec x y i) * M i j * tensorVec x y j -
        star (tensorVec w z i) * M i j * tensorVec w z j‖ =
      ‖star (tensorVec x y i - tensorVec w z i) * M i j * tensorVec x y j +
        star (tensorVec w z i) * M i j * (tensorVec x y j - tensorVec w z j)‖ := by
          rw [star_sub]; congr 1; ring
    _ ≤ ‖star (tensorVec x y i - tensorVec w z i) * M i j * tensorVec x y j‖ +
        ‖star (tensorVec w z i) * M i j * (tensorVec x y j - tensorVec w z j)‖ := norm_add_le _ _
    _ = ‖tensorVec x y i - tensorVec w z i‖ * ‖M i j‖ * ‖tensorVec x y j‖ +
        ‖tensorVec w z i‖ * ‖M i j‖ * ‖tensorVec x y j - tensorVec w z j‖ := by
          simp only [norm_mul, norm_star]
    _ ≤ (2 * κ * ε) * maxEntry M * (κ ^ 2) +
        κ ^ 2 * maxEntry M * (2 * κ * ε) := by
          exact add_le_add
            (mul_le_mul
              (mul_le_mul hi (entry_le M i j) (norm_nonneg _) (by positivity))
              hjx (norm_nonneg _) (mul_nonneg (by positivity) hm))
            (mul_le_mul
              (mul_le_mul hiw (entry_le M i j) (norm_nonneg _) (sq_nonneg κ))
              hj (norm_nonneg _) (mul_nonneg (sq_nonneg κ) hm))
    _ = 4 * maxEntry M * κ ^ 3 * ε := by ring

private lemma quartic_continuity (d : ℕ) (hd : 0 < d) (M : Bip d) (γ κ ε : ℝ)
    (hM : FlatInput M γ) (hε : 0 < ε)
    (w x y z : Vec d) (hw : AmplitudeBound κ w) (hx : AmplitudeBound κ x)
    (hy : AmplitudeBound κ y) (hz : AmplitudeBound κ z)
    (hxw : CloseCoordinates ε x w) (hyz : CloseCoordinates ε y z) :
    |Q M x y - Q M w z| ≤ 4 * γ * κ ^ 3 * ε := by
  have hκ : 0 ≤ κ := amplitude_nonneg hd hx
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd2 : 0 < (d : ℝ) ^ 2 := sq_pos_of_pos hdR
  have hsum : |productValue M x y - productValue M w z| ≤
      (d : ℝ) ^ 4 * (4 * maxEntry M * κ ^ 3 * ε) := by
    unfold productValue
    rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
    calc
      |(∑ i, ((∑ j, star (tensorVec x y i) * M i j * tensorVec x y j) -
          ∑ j, star (tensorVec w z i) * M i j * tensorVec w z j)).re| ≤
          ‖∑ i, ((∑ j, star (tensorVec x y i) * M i j * tensorVec x y j) -
          ∑ j, star (tensorVec w z i) * M i j * tensorVec w z j)‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i, ‖(∑ j, star (tensorVec x y i) * M i j * tensorVec x y j) -
          ∑ j, star (tensorVec w z i) * M i j * tensorVec w z j‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin d × Fin d, ∑ j : Fin d × Fin d,
          (4 * maxEntry M * κ ^ 3 * ε) := by
            apply Finset.sum_le_sum
            intro i _
            rw [← Finset.sum_sub_distrib]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
              quadratic_entry_difference M hκ hε.le hx hy hw hz hxw hyz i j)
      _ = (d : ℝ) ^ 4 * (4 * maxEntry M * κ ^ 3 * ε) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
            ring
  have hbound : (d : ℝ)^2 * maxEntry M ≤ γ := hM.2.2.2
  calc
    |Q M x y - Q M w z| = |productValue M x y - productValue M w z| / (d : ℝ)^2 := by
      simp only [Q, ← sub_div, abs_div, abs_of_nonneg hd2.le]
    _ ≤ ((d : ℝ)^4 * (4 * maxEntry M * κ^3 * ε)) / (d : ℝ)^2 :=
      div_le_div_of_nonneg_right hsum hd2.le
    _ = 4 * ((d : ℝ)^2 * maxEntry M) * κ^3 * ε := by field_simp [ne_of_gt hdR] <;> ring
    _ ≤ 4 * γ * κ^3 * ε := by gcongr

theorem solution (d : ℕ) (hd : 0 < d) (M : Bip d) (γ κ ε : ℝ)
    (hM : FlatInput M γ) (hε : 0 < ε)
    (w x y z : Vec d) (hw : AmplitudeBound κ w) (hx : AmplitudeBound κ x)
    (hy : AmplitudeBound κ y) (hz : AmplitudeBound κ z)
    (hxw : CloseCoordinates ε x w) (hyz : CloseCoordinates ε y z) :
    |Q M x y - Q M w z| ≤ 4*γ*κ^3*ε := by
  exact quartic_continuity d hd M γ κ ε hM hε w x y z hw hx hy hz hxw hyz
