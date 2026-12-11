-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_bd_cart_eps1_age3_no_root
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:21:46.548591+00:00
-- url     : https://prove2.me/submissions/758436b4-d934-41d2-ad80-014fcc82709c

import Theorems.hex_5a.hex_1c.Thm_HypercubeStarConesSNF_hyp_star_two_sq_lt_pow2_3d

open HypercubeStarConesSNF

theorem solution (a d m : Nat) (ha : 3 ≤ a) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    let u := 2 ^ d * (d * (m + 1) + 2)
    let w := (d + 2) * (d + 2) - m
    (a - 1) * w < (a - 2) * u := by
  intro u w
  have h2w_lt_u : 2 * w < u := by
    if hd2 : d = 2 then
      subst hd2
      have h4 : 2 ^ 2 = 4 := rfl
      have h16 : (2 + 2) * (2 + 2) = 16 := rfl
      dsimp only [u, w]
      rw [h4, h16]
      omega
    else
      have hd3 : 3 ≤ d := by omega
      have h3 := hyp_star_two_sq_lt_pow2_3d d hd3
      have hu_min : 2 ^ d * (3 * d + 2) ≤ u := by
        apply Nat.mul_le_mul_left
        have hdm : d * 3 ≤ d * (m + 1) := Nat.mul_le_mul_left d (by omega)
        omega
      omega
  have h1 : (a - 1) * w ≤ 2 * (a - 2) * w := Nat.mul_le_mul_right w (by omega)
  have h2 : 2 * (a - 2) * w = (a - 2) * (2 * w) := by
    rw [Nat.mul_assoc 2 (a - 2) w, Nat.mul_left_comm 2 (a - 2) w, ← Nat.mul_assoc (a - 2) 2 w]
  have h3 : (a - 2) * (2 * w) < (a - 2) * u :=
    Nat.mul_lt_mul_of_pos_left h2w_lt_u (by omega)
  omega
