-- Prove2me | solution 1 for CollectiveTreeExploration.Async.LB.BCR.Cnext_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:36:25.519978+00:00
-- url     : https://prove2.me/submissions/f39b202f-2339-4300-a74b-c56cbfc41918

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


namespace CollectiveTreeExploration.Async.LB.BCR
open scoped BigOperators
theorem Cnext_ge' (C : ℝ) (D : ℕ) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    C + γ * Real.sqrt C ≤ Cnext C D := by
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set m := mOf C with hm
  set e := eOf C D with he
  have hmC : C + 1024 ≤ (m : ℝ) := by
    rw [hm, mOf]; push_cast; linarith [Nat.le_ceil C]
  have hmC' : (m : ℝ) ≤ C + 1025 := by
    rw [hm, mOf]; push_cast; linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ C)]
  have heC : (e : ℝ) ≤ C * D + 1 := by
    rw [he, eOf]; linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ C * D)]
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hG := Gf_ge' m hm1
  set G := Gf m m 0 0 with hGdef
  set x := Real.sqrt C with hx
  set q := Real.sqrt (m : ℝ) with hq
  have hx2 : x ^ 2 = C := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = m := Real.sq_sqrt (by linarith)
  have hx1 : 1 ≤ x := by rw [hx]; exact Real.one_le_sqrt.mpr hC
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq32 : 32 ≤ q := by
    rw [hq]; apply Real.le_sqrt_of_sq_le; linarith
  have hq33 : q ≤ 33 * x := by
    have h1 : q ≤ Real.sqrt (1089 * C) := by
      rw [hq]; apply Real.sqrt_le_sqrt; linarith
    have h2 : Real.sqrt (1089 * C) = 33 * x := by
      rw [Real.sqrt_mul (by norm_num), hx, show (1089 : ℝ) = 33 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    linarith
  have hDn : (Dnext C D : ℝ) = 1 + e + 3 * ((m : ℝ) * m) * D := by
    rw [Dnext]; push_cast; ring
  have hDpos : (0 : ℝ) < Dnext C D := by rw [hDn]; positivity
  have hCn : Cnext C D = C * ↑D * (↑(m * m) + ↑m * G) / ↑(Dnext C D) := by
    unfold Cnext; rw [← hm]
  rw [hCn, le_div_iff₀ hDpos, hDn]
  clear_value G x q m e
  clear hCn hDn hDpos hGdef
  push_cast
  have hγ : γ = 1 / 2112 := rfl
  have hR : C * D * (3 * (m : ℝ) ^ 2 + m * q / 8) ≤ C * D * ((m : ℝ) * m + m * G) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : (m : ℝ) * (2 * m + q / 8) ≤ m * G := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); exact hG
    nlinarith
  have hmq : (m : ℝ) = q ^ 2 := hq2.symm
  have hL : (C + γ * x) * (1 + e + 3 * ((m : ℝ) * m) * D) ≤
      (C + γ * x) * (C * D + 2 + 3 * (m : ℝ) ^ 2 * D) := by
    apply mul_le_mul_of_nonneg_left _ (by rw [hγ]; positivity)
    nlinarith
  have k1 : C * (C * D + 2) ≤ C * D * m := by
    have : C * D + 2 ≤ D * m := by nlinarith
    nlinarith
  have k2 : γ * x * (C * D + 2 + 3 * (m : ℝ) ^ 2 * D) ≤ γ * x * (4 * (m : ℝ) ^ 2 * D) := by
    apply mul_le_mul_of_nonneg_left _ (by rw [hγ]; positivity)
    have hm2 : C + 2 ≤ (m : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hm2 (by linarith : (0 : ℝ) ≤ D)]
  have k3 : γ * x * (4 * (m : ℝ) ^ 2 * D) ≤ C * D * m * q / 16 := by
    have h64 : 64 * γ * q ≤ x := by rw [hγ]; linarith
    rw [← hx2, hmq]
    have hD0 : (0 : ℝ) ≤ D := by linarith
    have : γ * x * (4 * (q ^ 2) ^ 2 * D) = (x * q ^ 3 * D / 16) * (64 * γ * q) := by ring
    rw [this]
    have : x ^ 2 * D * q ^ 2 * q / 16 = (x * q ^ 3 * D / 16) * x := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left h64 (by positivity)
  have k4 : C * D * m * q / 16 ≤ C * D * m * q / 8 - C * D * m := by
    have : 0 ≤ C * D * m := by positivity
    nlinarith
  nlinarith [hR, hL]
end CollectiveTreeExploration.Async.LB.BCR


open CollectiveTreeExploration.Async.LB.BCR in
theorem solution (C : ℝ) (D : ℕ) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    C + γ * Real.sqrt C ≤ Cnext C D := Cnext_ge' C D hC hD
