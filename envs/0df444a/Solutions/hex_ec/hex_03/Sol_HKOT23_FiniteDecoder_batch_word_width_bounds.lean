-- Prove2me | solution 1 for HKOT23.FiniteDecoder.batch_word_width_bounds
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T01:22:59.732327+00:00
-- url     : https://prove2.me/submissions/5a148ad4-bdcf-4fc0-8f95-2148d0f2aaa7

import Mathlib

set_option autoImplicit false
set_option linter.all false

theorem solution (b h L f v : ℕ) :
    let d := 2^b
    let m := 2^h
    let M := (10*d)^L
    let S := 2^f
    let D := 5^(2*L)
    let O := 2^(f+h)
    let G := S*(2*(M*M))
    let B := (d+1)*(m*G)+O
    let P := (2*d*B)^v
    let g := f+1+2*((b+4)*L)
    let e := b+2+h+g
    let p := (1+b+e)*v
    let w := 8+6*L+f+h+b+e+2*p
    5 < 2^w ∧ M < 2^w ∧ 2*(M*M) < 2^w ∧ G+1 < 2^w ∧ 2*D ≤ 2^w ∧
    m*G < 2^w ∧ B < 2^w ∧ P < 2^w ∧ 2*((2*d)*(P*P)) < 2^w := by
  intro d m M S D O G B P g e p w
  have dpos : 0 < d := by dsimp [d]; positivity
  have Spos : 0 < S := by dsimp [S]; positivity
  have hM : M ≤ 2^((b+4)*L) := by
    change (10*2^b)^L ≤ 2^((b+4)*L)
    rw [pow_mul, pow_add]
    apply Nat.pow_le_pow_left
    norm_num
    omega
  have hD : D ≤ 2^(6*L) := by
    change 5^(2*L) ≤ 2^(6*L)
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide : 5^2 ≤ 2^6) _
  have hG : G ≤ 2^g := by
    change 2^f*(2*(M*M)) ≤ 2^(f+1+2*((b+4)*L))
    rw [pow_add, pow_add, two_mul ((b+4)*L), pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hM hM)) |>.trans_eq (by ring)
  have hshift : f+h ≤ (b+1)+h+g := by dsimp [g]; omega
  have hB : B ≤ 2^e := by
    have H₁ : (d+1)*(m*G) ≤ 2^((b+1)+h+g) := by
      have hd' : d+1 ≤ 2^b*2 := by change 2^b+1 ≤ _; omega
      calc
        _ ≤ (2^b*2)*(m*2^g) := Nat.mul_le_mul hd' (Nat.mul_le_mul_left m hG)
        _ = _ := by dsimp [m]; simp only [pow_add,pow_one]; ring
    have H₂ : O ≤ 2^((b+1)+h+g) := Nat.pow_le_pow_right (by decide) hshift
    change (d+1)*(m*G)+O ≤ 2^(b+2+h+g)
    rw [show b+2+h+g = (b+1+h+g)+1 by omega, pow_succ]
    omega
  have hP : P ≤ 2^p := by
    change (2*d*B)^v ≤ 2^((1+b+e)*v)
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul_left _ hB
  have hScore : 2*((2*d)*(P*P)) ≤ 2^(2+b+2*p) := by
    rw [two_mul p, pow_add, pow_add, pow_add]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hP hP))).trans_eq
    dsimp [d]
    ring
  have strictly {x k : ℕ} (H : x ≤ 2^k) (Hk : k < w) : x < 2^w :=
    H.trans_lt (Nat.pow_lt_pow_right (by decide) Hk)
  have hG₁ : G+1 ≤ 2^(g+1) := by
    rw [pow_succ]
    have : 0 < 2^g := by positivity
    omega
  have hD₁ : 2*D ≤ 2^(6*L+1) := by rw [pow_succ]; omega
  have hUnscaled : 2*(M*M) ≤ G := by
    change 2*(M*M) ≤ S*(2*(M*M))
    simpa using Nat.mul_le_mul_right (2*(M*M)) Spos
  have hSum : m*G ≤ B := by
    change m*G ≤ (d+1)*(m*G)+O
    calc
      m*G = 1*(m*G) := (one_mul _).symm
      _ ≤ (d+1)*(m*G) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.le_add_right ..
  have hbW : e < w := by dsimp [w]; omega
  refine ⟨strictly (k := 3) (by decide) (by dsimp [w]; omega),
    strictly hM (by dsimp [w,e,g]; omega),
    strictly (hUnscaled.trans hG) (by dsimp [w,e]; omega),
    strictly hG₁ (by dsimp [w,e]; omega),
    (strictly hD₁ (by dsimp [w]; omega)).le,
    strictly (hSum.trans hB) hbW, strictly hB hbW,
    strictly hP (by dsimp [w]; omega),
    strictly hScore (by dsimp [w]; omega)⟩
