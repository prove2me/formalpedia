-- Prove2me | solution 1 for CollectiveTreeExploration.Async.LB.BCR.Gf_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:36:19.122141+00:00
-- url     : https://prove2.me/submissions/adf7cea1-a16c-4ec3-ac58-dc2add0a5576

import Definitions.hex_08.hex_c1.Def_CollectiveTreeExploration_Async_LB_BCR


namespace CollectiveTreeExploration.Async.LB.BCR
open scoped BigOperators
noncomputable section
def rad : ℕ → (ℤ → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f => rad n (fun x => (f (x + 1) + f (x - 1)) / 2)
theorem rad_add (n : ℕ) : ∀ f g : ℤ → ℝ, rad n (fun x => f x + g x) = rad n f + rad n g := by
  induction n with
  | zero => intro f g; simp [rad]
  | succ n ih =>
    intro f g
    simp only [rad]
    rw [← ih]
    congr 1; funext x; ring
theorem rad_smul (n : ℕ) : ∀ (c : ℝ) (f : ℤ → ℝ), rad n (fun x => c * f x) = c * rad n f := by
  induction n with
  | zero => intro c f; simp [rad]
  | succ n ih =>
    intro c f
    simp only [rad]
    rw [← ih]
    congr 1; funext x; ring
theorem rad_const (n : ℕ) : ∀ c : ℝ, rad n (fun _ => c) = c := by
  induction n with
  | zero => intro c; simp [rad]
  | succ n ih =>
    intro c
    simp only [rad]
    rw [show (fun _ : ℤ => (c + c) / 2) = fun _ => c by funext; ring]
    exact ih c
theorem rad_mono (n : ℕ) : ∀ f g : ℤ → ℝ, (∀ x, f x ≤ g x) → rad n f ≤ rad n g := by
  induction n with
  | zero => intro f g h; simp [rad, h]
  | succ n ih =>
    intro f g h
    simp only [rad]
    apply ih
    intro x
    have := h (x + 1); have := h (x - 1); linarith
theorem rad_congr (n : ℕ) (f g : ℤ → ℝ) (h : ∀ x, f x = g x) : rad n f = rad n g := by
  rw [show f = g from funext h]
theorem rad_sq (n : ℕ) : rad n (fun x => ((x : ℝ)) ^ 2) = n := by
  induction n with
  | zero => simp [rad]
  | succ n ih =>
    simp only [rad]
    rw [rad_congr n _ (fun x => ((x : ℝ)) ^ 2 + 1) (by intro x; push_cast; ring), rad_add, ih,
      rad_const]
    push_cast; ring
theorem rad_four (n : ℕ) : rad n (fun x => ((x : ℝ)) ^ 4) = 3 * (n : ℝ) ^ 2 - 2 * n := by
  induction n with
  | zero => simp [rad]
  | succ n ih =>
    simp only [rad]
    rw [rad_congr n _ (fun x => ((x : ℝ)) ^ 4 + (6 * ((x : ℝ)) ^ 2 + 1))
      (by intro x; push_cast; ring), rad_add, ih, rad_add, rad_smul, rad_sq, rad_const]
    push_cast; ring
theorem abs_ge_poly (x t : ℝ) (ht : 0 < t) : x ^ 2 / t - x ^ 4 / (4 * t ^ 3) ≤ |x| := by
  set u := |x| / t with hu
  have hu0 : 0 ≤ u := by positivity
  have hx : |x| = u * t := by rw [hu]; field_simp
  have h2 : x ^ 2 = (u * t) ^ 2 := by rw [← hx, sq_abs]
  have h4 : x ^ 4 = (u * t) ^ 4 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, h2]; ring
  rw [h2, h4, hx]
  have key : u ^ 2 - u ^ 4 / 4 ≤ u := by
    nlinarith [mul_nonneg (sq_nonneg (u - 6 / 5)) (by linarith : (0 : ℝ) ≤ u + 12 / 5),
      mul_nonneg hu0 (mul_nonneg (sq_nonneg (u - 6 / 5)) (by linarith : (0 : ℝ) ≤ u + 12 / 5))]
  have : (u * t) ^ 2 / t - (u * t) ^ 4 / (4 * t ^ 3) = (u ^ 2 - u ^ 4 / 4) * t := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right key ht.le
theorem rad_abs_ge (n : ℕ) (hn : 1 ≤ n) : Real.sqrt n / 4 ≤ rad n (fun x => |((x : ℝ))|) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set t := Real.sqrt n with ht
  have htpos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = n := Real.sq_sqrt (by linarith)
  have hle : rad n (fun x => ((x : ℝ)) ^ 2 * (1 / t) + ((x : ℝ)) ^ 4 * (-(1 / (4 * t ^ 3)))) ≤
      rad n (fun x => |((x : ℝ))|) := by
    apply rad_mono
    intro x
    have := abs_ge_poly (x : ℝ) t htpos
    have e : ((x : ℝ)) ^ 2 * (1 / t) + ((x : ℝ)) ^ 4 * (-(1 / (4 * t ^ 3))) =
        (x : ℝ) ^ 2 / t - (x : ℝ) ^ 4 / (4 * t ^ 3) := by ring
    rw [e]; exact this
  rw [rad_add] at hle
  rw [rad_congr n (fun x => ((x : ℝ)) ^ 2 * (1 / t)) (fun x => (1 / t) * ((x : ℝ)) ^ 2)
    (by intro; ring), rad_smul, rad_sq,
    rad_congr n (fun x => ((x : ℝ)) ^ 4 * (-(1 / (4 * t ^ 3))))
      (fun x => (-(1 / (4 * t ^ 3))) * ((x : ℝ)) ^ 4) (by intro; ring), rad_smul, rad_four] at hle
  refine le_trans ?_ hle
  rw [← ht2]
  have h3 : t ^ 3 = t * t ^ 2 := by ring
  field_simp
  nlinarith [htpos, sq_nonneg t, pow_pos htpos 3, pow_pos htpos 4]
theorem Gf_eq (m : ℕ) (r : ℕ) : ∀ nL nR : ℕ, nL + nR + r = m →
    Gf m r nL nR = r / 2 + 3 * (m : ℝ) / 2 +
      rad r (fun x => |((nL : ℝ)) - nR + x|) / 2 := by
  induction r with
  | zero =>
    intro nL nR h
    simp only [Gf, rad]
    have hm : (m : ℝ) = nL + nR := by exact_mod_cast (by omega : m = nL + nR)
    rcases le_total nL nR with hl | hl
    · rw [min_eq_left hl]
      have : (nL : ℝ) ≤ nR := by exact_mod_cast hl
      rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; rw [hm]; ring
    · rw [min_eq_right hl]
      have : (nR : ℝ) ≤ nL := by exact_mod_cast hl
      rw [abs_of_nonneg (by push_cast; linarith)]; push_cast; rw [hm]; ring
  | succ r ih =>
    intro nL nR h
    simp only [Gf]
    rw [ih (nL + 1) nR (by omega), ih nL (nR + 1) (by omega)]
    simp only [rad]
    rw [rad_congr r (fun x => (|((nL : ℝ)) - nR + ((x + 1 : ℤ) : ℝ)| +
        |((nL : ℝ)) - nR + ((x - 1 : ℤ) : ℝ)|) / 2)
      (fun x => (1 / 2) * |(((nL + 1 : ℕ)) : ℝ) - nR + x| + (1 / 2) * |((nL : ℝ)) -
        ((nR + 1 : ℕ) : ℝ) + x|) (by intro x; push_cast; ring_nf), rad_add, rad_smul, rad_smul]
    push_cast; ring
theorem Gf_ge' (m : ℕ) (hm : 1 ≤ m) : 2 * (m : ℝ) + Real.sqrt m / 8 ≤ Gf m m 0 0 := by
  rw [Gf_eq m m 0 0 (by omega)]
  have := rad_abs_ge m hm
  have e : rad m (fun x => |((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) + x|) = rad m (fun x => |((x : ℝ))|) :=
    rad_congr m _ _ (by intro x; simp)
  rw [e]
  linarith
end
end CollectiveTreeExploration.Async.LB.BCR


open CollectiveTreeExploration.Async.LB.BCR in
theorem solution (m : ℕ) (hm : 1 ≤ m) : 2 * (m : ℝ) + Real.sqrt m / 8 ≤ Gf m m 0 0 := Gf_ge' m hm
