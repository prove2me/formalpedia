-- Prove2me | solution 1 for VSPSqrt.raz_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T22:42:33.755357+00:00
-- url     : https://prove2.me/submissions/700f6dbf-c2b3-4f20-8c88-b9bef1dca9db

import Mathlib
import Definitions.hex_aa.hex_b7.Def_VSPSqrt_VSP

open MeasureTheory

namespace VSPSqrt.RazAux

/-- Uniform average of a real function on a finite type. -/
noncomputable def avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

section Avg
variable {α β : Type*} [Fintype α] [Fintype β]

lemma avg_add (f g : α → ℝ) : avg (fun a => f a + g a) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

lemma avg_sub (f g : α → ℝ) : avg (fun a => f a - g a) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

lemma avg_const_mul (c : ℝ) (f : α → ℝ) : avg (fun a => c * f a) = c * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_mul_const (c : ℝ) (f : α → ℝ) : avg (fun a => f a * c) = avg f * c := by
  simp only [avg, ← Finset.sum_mul]; ring

lemma avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  have : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

lemma avg_finsum {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) :
    avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, avg (f i) := by
  simp only [avg, Finset.sum_div]; rw [Finset.sum_comm]

lemma avg_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

lemma avg_nonneg {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f := by
  unfold avg; exact div_nonneg (Finset.sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

lemma avg_prod (f : α × β → ℝ) : avg f = avg (fun a => avg (fun b => f (a, b))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [← Finset.sum_div, div_div, mul_comm]

lemma avg_cons {R : Type*} [Fintype R] (k : ℕ) (f : (Fin (k+1) → R) → ℝ) :
    avg f = avg (fun a : R => avg (fun τ : Fin k → R => f (Fin.cons a τ))) := by
  rw [← avg_prod (fun p : R × (Fin k → R) => f (Fin.cons p.1 p.2))]
  unfold avg
  congr 1
  · exact (Fintype.sum_equiv (Fin.consEquiv fun _ => R) _ _ (fun p => rfl)).symm
  · rw [Fintype.card_congr (Fin.consEquiv fun _ => R)]

lemma avg_bool (g : Bool → ℝ) : avg g = (g true + g false) / 2 := by
  simp [avg]

lemma sq_avg_le [Nonempty α] (f : α → ℝ) : avg f ^ 2 ≤ avg (fun a => f a ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) f
  unfold avg
  have hc : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [div_pow, div_le_div_iff₀ (by positivity) hc]
  nlinarith [mul_le_mul_of_nonneg_left h hc.le]

lemma cs_avg (f g : α → ℝ) :
    avg (fun a => f a * g a) ^ 2 ≤ avg (fun a => f a ^ 2) * avg (fun a => g a ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  unfold avg
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

lemma cheb [Nonempty α] (f : α → ℝ) (m V : ℝ) (hm : 0 < m) (h1 : avg f = m)
    (h2 : avg (fun a => f a ^ 2) ≤ m ^ 2 + V) :
    ((Finset.univ.filter (fun a => f a ≤ 0)).card : ℝ) / Fintype.card α ≤ V / m ^ 2 := by
  have hvar : avg (fun a => (f a - m) ^ 2) ≤ V := by
    have : avg (fun a => (f a - m) ^ 2) = avg (fun a => f a ^ 2) - 2 * m * avg f + m ^ 2 := by
      rw [show (fun a => (f a - m) ^ 2) = fun a => (f a ^ 2 - 2 * m * f a) + m ^ 2 from by
        funext a; ring]
      rw [avg_add, avg_sub, avg_const_mul, avg_const]
    rw [this, h1]; nlinarith
  have hind : avg (fun a => if f a ≤ 0 then m ^ 2 else 0) ≤ avg (fun a => (f a - m) ^ 2) := by
    apply avg_mono; intro a; split_ifs with h
    · nlinarith
    · positivity
  have heq : avg (fun a => if f a ≤ 0 then m ^ 2 else 0) =
      m ^ 2 * (((Finset.univ.filter (fun a => f a ≤ 0)).card : ℝ) / Fintype.card α) := by
    unfold avg
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
  rw [le_div_iff₀ (by positivity)]
  nlinarith

end Avg

section IID
variable {R : Type*} [Fintype R] [Nonempty R]

lemma iid_mean (f : R → ℝ) : ∀ k : ℕ, avg (fun ω : Fin k → R => ∑ i, f (ω i)) = k * avg f
  | 0 => by simp [avg_const]
  | k + 1 => by
    rw [avg_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [avg_add (fun _ => f _), avg_const, iid_mean f k]
    change avg f + _ = _; push_cast; ring

lemma iid_sq (f : R → ℝ) : ∀ k : ℕ, avg (fun ω : Fin k → R => (∑ i, f (ω i)) ^ 2) =
    k * avg (fun a => f a ^ 2) + k * (k - 1) * avg f ^ 2
  | 0 => by simp [avg_const]
  | k + 1 => by
    rw [avg_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have h : ∀ a : R, avg (fun τ : Fin k → R => (f a + ∑ i, f (τ i)) ^ 2) =
        f a ^ 2 + 2 * f a * (k * avg f) +
          (k * avg (fun a => f a ^ 2) + k * (k - 1) * avg f ^ 2) := by
      intro a
      rw [show (fun τ : Fin k → R => (f a + ∑ i, f (τ i)) ^ 2) =
          fun τ => (f a ^ 2 + (2 * f a) * ∑ i, f (τ i)) + (∑ i, f (τ i)) ^ 2 from by
        funext τ; ring]
      rw [avg_add, avg_add, avg_const, avg_const_mul, iid_mean, iid_sq f k]
    simp only [h]
    rw [show (fun a : R => f a ^ 2 + 2 * f a * (k * avg f) +
          (k * avg (fun a => f a ^ 2) + k * (k - 1) * avg f ^ 2)) =
        fun a => (f a ^ 2 + f a * (2 * (k * avg f))) +
          (k * avg (fun a => f a ^ 2) + k * (k - 1) * avg f ^ 2) from by funext a; ring]
    rw [avg_add, avg_add, avg_const, avg_mul_const]
    push_cast; ring

lemma iid_sq_le (f : R → ℝ) (k : ℕ) : avg (fun ω : Fin k → R => (∑ i, f (ω i)) ^ 2) ≤
    k * avg (fun a => f a ^ 2) + (k : ℝ) ^ 2 * avg f ^ 2 := by
  rw [iid_sq]
  have : (k : ℝ) * (k - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (avg f)]

end IID

section Rad

/-- `±1` from a bit. -/
def sgnb (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sgnb_true : sgnb true = 1 := rfl
@[simp] lemma sgnb_false : sgnb false = -1 := rfl

lemma sgnb_sq (b : Bool) : sgnb b ^ 2 = 1 := by cases b <;> simp [sgnb]

/-- A Rademacher sum `∑ ±y_c`. -/
noncomputable def rad {n : ℕ} (y : Fin n → ℝ) (σ : Fin n → Bool) : ℝ := ∑ c, sgnb (σ c) * y c

lemma rad_cons {n : ℕ} (y : Fin (n + 1) → ℝ) (a : Bool) (τ : Fin n → Bool) :
    rad y (Fin.cons a τ) = sgnb a * y 0 + rad (fun i => y i.succ) τ := by
  simp [rad, Fin.sum_univ_succ]

lemma rad_mul : ∀ (n : ℕ) (y z : Fin n → ℝ),
    avg (fun σ => rad y σ * rad z σ) = ∑ c, y c * z c
  | 0, y, z => by simp [rad, avg_const]
  | n + 1, y, z => by
    rw [avg_cons]
    simp only [rad_cons]
    have h : ∀ a : Bool, avg (fun τ : Fin n → Bool =>
        (sgnb a * y 0 + rad (fun i => y i.succ) τ) * (sgnb a * z 0 + rad (fun i => z i.succ) τ)) =
        sgnb a ^ 2 * (y 0 * z 0) + sgnb a * (y 0 * avg (rad fun i => z i.succ) +
          z 0 * avg (rad fun i => y i.succ)) + ∑ c : Fin n, y c.succ * z c.succ := by
      intro a
      rw [← rad_mul n]
      rw [show (fun τ : Fin n → Bool =>
          (sgnb a * y 0 + rad (fun i => y i.succ) τ) * (sgnb a * z 0 + rad (fun i => z i.succ) τ)) =
          fun τ => (sgnb a ^ 2 * (y 0 * z 0) + (sgnb a * (y 0 * rad (fun i => z i.succ) τ +
            z 0 * rad (fun i => y i.succ) τ))) +
            rad (fun i => y i.succ) τ * rad (fun i => z i.succ) τ from by funext τ; ring]
      rw [avg_add, avg_add, avg_const, avg_const_mul, avg_add, avg_const_mul, avg_const_mul]
    simp only [h]
    rw [avg_bool, Fin.sum_univ_succ]
    simp only [sgnb_true, sgnb_false]; ring

lemma rad_four : ∀ (n : ℕ) (y : Fin n → ℝ),
    avg (fun σ => rad y σ ^ 4) ≤ 3 * (∑ c, y c ^ 2) ^ 2
  | 0, y => by simp [rad, avg_const]
  | n + 1, y => by
    rw [avg_cons]
    simp only [rad_cons]
    set y' : Fin n → ℝ := fun i => y i.succ
    have hq : avg (fun τ => rad y' τ ^ 2) = ∑ c, y' c ^ 2 := by
      have := rad_mul n y' y'
      simp only [← sq] at this
      exact this
    have h : ∀ a : Bool, avg (fun τ : Fin n → Bool => (sgnb a * y 0 + rad y' τ) ^ 4) =
        sgnb a ^ 4 * y 0 ^ 4 + sgnb a ^ 3 * (4 * y 0 ^ 3) * avg (rad y') +
          sgnb a ^ 2 * (6 * y 0 ^ 2) * avg (fun τ => rad y' τ ^ 2) +
          sgnb a * (4 * y 0) * avg (fun τ => rad y' τ ^ 3) + avg (fun τ => rad y' τ ^ 4) := by
      intro a
      rw [show (fun τ : Fin n → Bool => (sgnb a * y 0 + rad y' τ) ^ 4) =
          fun τ => (((sgnb a ^ 4 * y 0 ^ 4 + sgnb a ^ 3 * (4 * y 0 ^ 3) * rad y' τ) +
            sgnb a ^ 2 * (6 * y 0 ^ 2) * rad y' τ ^ 2) +
            sgnb a * (4 * y 0) * rad y' τ ^ 3) + rad y' τ ^ 4 from by funext τ; ring]
      rw [avg_add, avg_add, avg_add, avg_add, avg_const, avg_const_mul, avg_const_mul,
        avg_const_mul]
    simp only [h]
    rw [avg_bool, Fin.sum_univ_succ, hq]
    have ih := rad_four n y'
    simp only [sgnb_true, sgnb_false]
    have hy : 0 ≤ ∑ c, y' c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
    change _ ≤ 3 * (y 0 ^ 2 + ∑ c, y' c ^ 2) ^ 2
    nlinarith [sq_nonneg (y 0), mul_nonneg (sq_nonneg (y 0)) hy]

end Rad

section Dither

/-- Dither thresholds `w_j = -1 + (2j+1)/L`. -/
noncomputable def dith (L : ℕ) (j : Fin L) : ℝ := -1 + (2 * (j : ℝ) + 1) / L

lemma dither_bound (L : ℕ) (hL : 0 < L) (K : ℝ) (hK : 0 < K) (t : ℝ) :
    |avg (fun j : Fin L => sgnb (decide (K * dith L j < t))) - t / K| ≤
      1 / L + t ^ 2 / K ^ 2 := by
  set s := t / K with hs
  set y : ℝ := ((s + 1) * L - 1) / 2 with hy
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hiff : ∀ j : Fin L, K * dith L j < t ↔ (j : ℕ) < ⌈y⌉₊ := by
    intro j
    rw [Nat.lt_ceil, ← lt_div_iff₀' hK, ← hs, dith, hy]
    constructor
    · intro h
      have h' : (2 * (j : ℝ) + 1) / L < s + 1 := by linarith
      rw [div_lt_iff₀ hLr] at h'
      linarith
    · intro h
      have h' : (2 * (j : ℝ) + 1) < (s + 1) * L := by linarith
      rw [← div_lt_iff₀ hLr] at h'
      linarith
  set c := min L ⌈y⌉₊ with hc
  have hsum : avg (fun j : Fin L => sgnb (decide (K * dith L j < t))) = 2 * (c : ℝ) / L - 1 := by
    have h1 : ∀ j : Fin L, sgnb (decide (K * dith L j < t)) =
        2 * (if (j : ℕ) < ⌈y⌉₊ then (1 : ℝ) else 0) - 1 := by
      intro j
      by_cases h : (j : ℕ) < ⌈y⌉₊
      · have := (hiff j).2 h; simp [sgnb, h, this]; norm_num
      · have := mt (hiff j).1 h; simp [sgnb, h, this]
    simp only [h1, avg, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Fin.card_filter_val_lt]
    field_simp
    rfl
  rw [hsum, ← div_pow, ← hs]
  have hL1 : (0 : ℝ) < 1 / L := by positivity
  by_cases h1 : 1 < s
  · have hcL : c = L := by
      apply min_eq_left
      have : (L : ℝ) - 1 / 2 < y := by rw [hy]; nlinarith
      have h2 := Nat.le_ceil y
      have : (L : ℝ) - 1 < ⌈y⌉₊ := by linarith
      have : L - 1 < ⌈y⌉₊ := by exact_mod_cast (by push_cast [Nat.cast_sub (by omega : 1 ≤ L)]; linarith : ((L - 1 : ℕ) : ℝ) < ⌈y⌉₊)
      omega
    rw [hcL, show 2 * (L : ℝ) / L - 1 = 1 by field_simp; ring]
    rw [abs_le]; constructor <;> nlinarith
  by_cases h2 : s < -1
  · have hc0 : c = 0 := by
      have : ⌈y⌉₊ = 0 := Nat.ceil_eq_zero.mpr (by rw [hy]; nlinarith)
      rw [hc, this]; simp
    rw [hc0]; simp only [Nat.cast_zero, mul_zero, zero_div, zero_sub]
    rw [abs_le]; constructor <;> nlinarith
  push Not at h1 h2
  have hyL : y ≤ L := by rw [hy]; nlinarith
  have hcy : c = ⌈y⌉₊ := min_eq_right (Nat.ceil_le.mpr hyL)
  have hlo : y ≤ c := hcy ▸ Nat.le_ceil y
  have hhi : (c : ℝ) < y + 1 := by
    rw [hcy]
    by_cases hy0 : 0 ≤ y
    · exact Nat.ceil_lt_add_one hy0
    · push Not at hy0
      rw [Nat.ceil_eq_zero.mpr hy0.le]; simp only [Nat.cast_zero]
      rw [hy]; nlinarith
  have e1 : 2 * (c : ℝ) / L - 1 - s = (2 * c - (s + 1) * L) / L := by field_simp; ring
  rw [e1, abs_le]
  have hyy : 2 * y = (s + 1) * L - 1 := by rw [hy]; ring
  constructor
  · have : -1 ≤ 2 * (c : ℝ) - (s + 1) * L := by linarith
    have : -(1 / (L : ℝ)) ≤ (2 * c - (s + 1) * L) / L := by
      rw [le_div_iff₀ hLr]; field_simp; linarith
    nlinarith [sq_nonneg s]
  · have : 2 * (c : ℝ) - (s + 1) * L ≤ 1 := by linarith
    have : (2 * c - (s + 1) * L) / L ≤ 1 / (L : ℝ) := by
      rw [div_le_div_iff_of_pos_right hLr]; linarith
    nlinarith [sq_nonneg s]

end Dither

section Geom

open VSPSqrt

variable {n : ℕ}

/-- The standard orthonormal basis of `ℝ^n`. -/
noncomputable abbrev eb (n : ℕ) : OrthonormalBasis (Fin n) ℝ (Vec n) :=
  EuclideanSpace.basisFun (Fin n) ℝ

/-- The Rademacher vector with signs `σ`. -/
noncomputable def rvec (σ : Fin n → Bool) : Vec n := ∑ c, sgnb (σ c) • eb n c

lemma inner_rvec (σ : Fin n → Bool) (a : Vec n) :
    inner ℝ (rvec σ) a = rad (fun c => inner ℝ (eb n c) a) σ := by
  simp only [rvec, sum_inner, real_inner_smul_left, rad]

lemma sum_inner_sq (a : Vec n) : ∑ c, inner ℝ (eb n c) a ^ 2 = ‖a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (eb n).sum_inner_mul_inner a a]
  congr 1; funext c; rw [real_inner_comm, sq]

lemma iso (a a' : Vec n) :
    avg (fun σ : Fin n → Bool => inner ℝ (rvec σ) a * inner ℝ (rvec σ) a') = inner ℝ a a' := by
  simp only [inner_rvec, rad_mul]
  rw [← (eb n).sum_inner_mul_inner a a']
  congr 1; funext c; rw [real_inner_comm]

lemma iso_sq (a : Vec n) :
    avg (fun σ : Fin n → Bool => inner ℝ (rvec σ) a ^ 2) = ‖a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← iso]; simp only [sq]

lemma four_moment (x : Vec n) (hx : ‖x‖ = 1) :
    avg (fun σ : Fin n → Bool => inner ℝ (rvec σ) x ^ 4) ≤ 3 := by
  simp only [inner_rvec]
  have := rad_four n (fun c => inner ℝ (eb n c) x)
  rwa [sum_inner_sq, hx, one_pow, one_pow, mul_one] at this

/-- The reflection `S_H = 2 P_H - I`. -/
noncomputable def Sop (H : Submodule ℝ (Vec n)) : Vec n →L[ℝ] Vec n :=
  (2 : ℝ) • H.starProjection - ContinuousLinearMap.id ℝ (Vec n)

lemma Sop_apply (H : Submodule ℝ (Vec n)) (v : Vec n) :
    Sop H v = (2 : ℝ) • H.starProjection v - v := by
  simp [Sop]

lemma Sop_symm (H : Submodule ℝ (Vec n)) (a b : Vec n) :
    inner ℝ (Sop H a) b = inner ℝ a (Sop H b) := by
  rw [Sop_apply, Sop_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, Submodule.inner_starProjection_left_eq_right]

lemma Sop_norm (H : Submodule ℝ (Vec n)) (a : Vec n) : ‖Sop H a‖ = ‖a‖ := by
  have hP : inner ℝ (H.starProjection a) a = ‖H.starProjection a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← Submodule.starProjection_eq_self_iff.mpr (H.starProjection_apply_mem a)]
    rw [Submodule.inner_starProjection_left_eq_right]
  have : ‖Sop H a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [Sop_apply, @norm_sub_sq_real, norm_smul, real_inner_smul_left, hP]
    simp only [Real.norm_two]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

lemma abs_inner_Sop_le (H : Submodule ℝ (Vec n)) (a b : Vec n) :
    |inner ℝ (Sop H a) b| ≤ ‖a‖ * ‖b‖ := by
  have := abs_real_inner_le_norm (Sop H a) b
  rwa [Sop_norm] at this

lemma Sop_of_mem (H : Submodule ℝ (Vec n)) (x : Vec n) (hx : x ∈ H) : Sop H x = x := by
  rw [Sop_apply, Submodule.starProjection_eq_self_iff.mpr hx]; module

lemma Sop_of_mem_perp (H : Submodule ℝ (Vec n)) (x : Vec n) (hx : x ∈ Hᗮ) :
    Sop H x = (-1 : ℝ) • x := by
  rw [Sop_apply, (Submodule.starProjection_apply_eq_zero_iff H).mpr hx]; simp

end Geom

section Variance

open VSPSqrt

variable {n : ℕ} {R : Type*} [Fintype R] [Nonempty R]

lemma mean_T (X : R → Vec n) (u : Vec n)
    (hu : ∀ c, inner ℝ c u = avg (fun a => inner ℝ c (X a)))
    (S : Vec n →L[ℝ] Vec n) (hS : ∀ a b, inner ℝ (S a) b = inner ℝ a (S b)) (k : ℕ) :
    avg (fun ω : (Fin k → R) × (Fin k → R) =>
      inner ℝ (S (∑ i, X (ω.1 i))) (∑ j, X (ω.2 j))) = (k : ℝ) ^ 2 * inner ℝ (S u) u := by
  rw [avg_prod]
  have h2 : ∀ ω1 : Fin k → R, avg (fun ω2 : Fin k → R =>
      inner ℝ (S (∑ i, X (ω1 i))) (∑ j, X (ω2 j))) = k * inner ℝ (S u) (∑ i, X (ω1 i)) := by
    intro ω1
    simp only [inner_sum]
    rw [iid_mean (fun a => inner ℝ (S (∑ i, X (ω1 i))) (X a)), ← hu, hS, real_inner_comm,
      ← inner_sum]
  simp only [h2]
  rw [avg_const_mul]
  simp only [inner_sum]
  rw [iid_mean (fun a => inner ℝ (S u) (X a)), ← hu]
  ring

lemma norm_eb (c : Fin n) : ‖eb n c‖ = 1 := (eb n).orthonormal.1 c

lemma sq_T (X : R → Vec n) (u : Vec n)
    (hu : ∀ c, inner ℝ c u = avg (fun a => inner ℝ c (X a)))
    (hF1 : ∀ c, avg (fun a => inner ℝ c (X a) ^ 2) ≤ ‖c‖ ^ 2) (hnu : ‖u‖ ≤ 1)
    (S : Vec n →L[ℝ] Vec n) (hS : ∀ a b, inner ℝ (S a) b = inner ℝ a (S b))
    (hSn : ∀ a, ‖S a‖ = ‖a‖) (k : ℕ) :
    avg (fun ω : (Fin k → R) × (Fin k → R) =>
      inner ℝ (S (∑ i, X (ω.1 i))) (∑ j, X (ω.2 j)) ^ 2) ≤
      (k : ℝ) ^ 2 * n + 2 * (k : ℝ) ^ 3 + (k : ℝ) ^ 4 * inner ℝ (S u) u ^ 2 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  rw [avg_prod]
  have h2 : ∀ ω1 : Fin k → R, avg (fun ω2 : Fin k → R =>
      inner ℝ (S (∑ i, X (ω1 i))) (∑ j, X (ω2 j)) ^ 2) ≤
      k * ‖∑ i, X (ω1 i)‖ ^ 2 + (k : ℝ) ^ 2 * inner ℝ (S u) (∑ i, X (ω1 i)) ^ 2 := by
    intro ω1
    calc avg (fun ω2 : Fin k → R => inner ℝ (S (∑ i, X (ω1 i))) (∑ j, X (ω2 j)) ^ 2)
        = avg (fun ω2 : Fin k → R => (∑ j, inner ℝ (S (∑ i, X (ω1 i))) (X (ω2 j))) ^ 2) := by
          simp only [inner_sum]
      _ ≤ k * avg (fun a => inner ℝ (S (∑ i, X (ω1 i))) (X a) ^ 2) +
          (k : ℝ) ^ 2 * avg (fun a => inner ℝ (S (∑ i, X (ω1 i))) (X a)) ^ 2 :=
          iid_sq_le (fun a => inner ℝ (S (∑ i, X (ω1 i))) (X a)) k
      _ ≤ k * ‖∑ i, X (ω1 i)‖ ^ 2 + (k : ℝ) ^ 2 * inner ℝ (S u) (∑ i, X (ω1 i)) ^ 2 := by
          rw [← hu (S (∑ i, X (ω1 i))), hS (∑ i, X (ω1 i)) u, real_inner_comm (∑ i, X (ω1 i))]
          gcongr
          exact (hF1 _).trans (by rw [hSn])
  have b1 : avg (fun ω1 : Fin k → R => ‖∑ i, X (ω1 i)‖ ^ 2) ≤ k * n + (k : ℝ) ^ 2 := by
    simp only [← sum_inner_sq]
    rw [avg_finsum]
    simp only [inner_sum]
    calc ∑ c, avg (fun ω : Fin k → R => (∑ i, inner ℝ (eb n c) (X (ω i))) ^ 2)
        ≤ ∑ c, ((k : ℝ) * 1 + (k : ℝ) ^ 2 * inner ℝ (eb n c) u ^ 2) := by
          refine Finset.sum_le_sum fun c _ =>
            (iid_sq_le (fun a => inner ℝ (eb n c) (X a)) k).trans ?_
          rw [← hu]
          gcongr
          exact (hF1 _).trans (by rw [norm_eb]; norm_num)
      _ = k * n + (k : ℝ) ^ 2 * ‖u‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_inner_sq]; simp
      _ ≤ k * n + (k : ℝ) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
  have b2 : avg (fun ω1 : Fin k → R => inner ℝ (S u) (∑ i, X (ω1 i)) ^ 2) ≤
      k + (k : ℝ) ^ 2 * inner ℝ (S u) u ^ 2 := by
    simp only [inner_sum]
    refine (iid_sq_le (fun a => inner ℝ (S u) (X a)) k).trans ?_
    rw [← hu]
    have : avg (fun a => inner ℝ (S u) (X a) ^ 2) ≤ 1 := (hF1 _).trans (by rw [hSn]; exact hu2)
    nlinarith
  calc avg (fun ω1 : Fin k → R => avg (fun ω2 : Fin k → R =>
        inner ℝ (S (∑ i, X ((ω1, ω2).1 i))) (∑ j, X ((ω1, ω2).2 j)) ^ 2))
      ≤ avg (fun ω1 : Fin k → R => k * ‖∑ i, X (ω1 i)‖ ^ 2 +
          (k : ℝ) ^ 2 * inner ℝ (S u) (∑ i, X (ω1 i)) ^ 2) := avg_mono h2
    _ = k * avg (fun ω1 : Fin k → R => ‖∑ i, X (ω1 i)‖ ^ 2) +
          (k : ℝ) ^ 2 * avg (fun ω1 : Fin k → R => inner ℝ (S u) (∑ i, X (ω1 i)) ^ 2) := by
        rw [avg_add, avg_const_mul, avg_const_mul]
    _ ≤ k * (k * n + (k : ℝ) ^ 2) + (k : ℝ) ^ 2 * (k + (k : ℝ) ^ 2 * inner ℝ (S u) u ^ 2) := by
        gcongr
    _ = _ := by ring

end Variance

section Sample

open VSPSqrt

variable {n : ℕ}

/-- One sample of public randomness: Rademacher signs and a dither index. -/
abbrev Smp (n : ℕ) := (Fin n → Bool) × Fin 128

/-- The clipping scale. -/
noncomputable def Kc : ℝ := 16

/-- Alice's bit for the sample `a`. -/
noncomputable def abit (a : Smp n) (x : Vec n) : Bool :=
  decide (Kc * dith 128 a.2 < inner ℝ (rvec a.1) x)

/-- The vector `b · r` contributed by a sample. -/
noncomputable def Xv (x : Vec n) (a : Smp n) : Vec n := sgnb (abit a x) • rvec a.1

/-- Its mean. -/
noncomputable def uv (x : Vec n) : Vec n := (Fintype.card (Smp n) : ℝ)⁻¹ • ∑ a, Xv x a

lemma inner_uv (x c : Vec n) : inner ℝ c (uv x) = avg (fun a => inner ℝ c (Xv x a)) := by
  simp only [uv, real_inner_smul_right, inner_sum, avg, inv_mul_eq_div]

lemma F1 (x c : Vec n) : avg (fun a : Smp n => inner ℝ c (Xv x a) ^ 2) ≤ ‖c‖ ^ 2 := by
  have : ∀ a : Smp n, inner ℝ c (Xv x a) ^ 2 = inner ℝ (rvec a.1) c ^ 2 := by
    intro a; rw [Xv, real_inner_smul_right, mul_pow, sgnb_sq, one_mul, real_inner_comm]
  simp only [this]
  rw [avg_prod]; simp only [avg_const]; rw [iso_sq]

lemma F2 (x : Vec n) : ‖uv x‖ ≤ 1 := by
  have h := inner_uv x (uv x)
  have h2 := sq_avg_le (fun a : Smp n => inner ℝ (uv x) (Xv x a))
  have h3 := F1 x (uv x)
  rw [← h, real_inner_self_eq_norm_sq] at h2
  nlinarith [norm_nonneg (uv x), sq_nonneg (‖uv x‖ ^ 2 - 1)]

lemma err_bound (x : Vec n) (hx : ‖x‖ = 1) (y : Vec n) :
    inner ℝ (uv x - Kc⁻¹ • x) y ^ 2 ≤ 14 / 65536 * ‖y‖ ^ 2 := by
  set t : (Fin n → Bool) → ℝ := fun σ => inner ℝ (rvec σ) x with ht
  set β : (Fin n → Bool) → ℝ := fun σ =>
    avg (fun j : Fin 128 => sgnb (decide (Kc * dith 128 j < t σ))) with hβ
  have h1 : inner ℝ (uv x - Kc⁻¹ • x) y =
      avg (fun σ => (β σ - t σ / Kc) * inner ℝ (rvec σ) y) := by
    have e1 : inner ℝ (uv x) y = avg (fun σ => β σ * inner ℝ (rvec σ) y) := by
      rw [real_inner_comm, inner_uv, avg_prod]
      congr 1; funext σ
      simp only [Xv, real_inner_smul_right, abit, hβ, ht]
      rw [avg_mul_const, real_inner_comm y (rvec σ)]
    have e2 : inner ℝ x y = avg (fun σ => t σ * inner ℝ (rvec σ) y) := (iso x y).symm
    rw [inner_sub_left, real_inner_smul_left, e1, e2, ← avg_const_mul, ← avg_sub]
    congr 1; funext σ; ring
  have h2 : avg (fun σ => (β σ - t σ / Kc) ^ 2) ≤ 14 / 65536 := by
    have hpt : ∀ σ, (β σ - t σ / Kc) ^ 2 ≤ 2 / 16384 + 2 / 65536 * t σ ^ 4 := by
      intro σ
      have hd := dither_bound 128 (by norm_num) Kc (by norm_num [Kc]) (t σ)
      have hK : Kc ^ 2 = 256 := by norm_num [Kc]
      rw [hK] at hd
      have habs := abs_le.mp hd
      have : (β σ - t σ / Kc) ^ 2 ≤ (1 / 128 + t σ ^ 2 / 256) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by push_cast at hd ⊢; exact hd) 2
      nlinarith [sq_nonneg (1 / 128 - t σ ^ 2 / 256)]
    have h4 := four_moment x hx
    calc avg (fun σ => (β σ - t σ / Kc) ^ 2) ≤ avg (fun σ => 2 / 16384 + 2 / 65536 * t σ ^ 4) :=
          avg_mono hpt
      _ = 2 / 16384 + 2 / 65536 * avg (fun σ => t σ ^ 4) := by
          rw [avg_add, avg_const, avg_const_mul]
      _ ≤ 14 / 65536 := by rw [ht]; nlinarith
  rw [h1]
  have hcs := cs_avg (fun σ => β σ - t σ / Kc) (fun σ => inner ℝ (rvec σ) y)
  rw [iso_sq] at hcs
  exact hcs.trans (by gcongr)

lemma signal (x : Vec n) (hx : ‖x‖ = 1) (H : Submodule ℝ (Vec n)) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hSx : Sop H x = ε • x) :
    7 / 4096 ≤ ε * inner ℝ (Sop H (uv x)) (uv x) := by
  set e := uv x - Kc⁻¹ • x with he
  have hen : ‖e‖ ^ 2 ≤ 14 / 65536 := by
    have := err_bound x hx e
    rw [← he, real_inner_self_eq_norm_sq] at this
    nlinarith [sq_nonneg (‖e‖ ^ 2), sq_nonneg (‖e‖), norm_nonneg e]
  have hen' : ‖e‖ ≤ 1 / 64 := by nlinarith [norm_nonneg e]
  have hu_eq : uv x = Kc⁻¹ • x + e := by rw [he]; abel
  have hsym : inner ℝ (Sop H e) x = ε * inner ℝ e x := by
    rw [Sop_symm, hSx, real_inner_smul_right]
  have a1 := abs_real_inner_le_norm e x
  have a2 := abs_inner_Sop_le H e e
  rw [hx, mul_one] at a1
  have hK : Kc⁻¹ = 1 / 16 := by norm_num [Kc]
  rw [hu_eq, map_add, map_smul, hSx]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hx, hsym, hK]
  have b1 := abs_le.mp a1
  have b2 := abs_le.mp a2
  rw [real_inner_comm x e] at b1 ⊢
  have hee : ‖e‖ * ‖e‖ ≤ 14 / 65536 := by nlinarith
  rcases hε with rfl | rfl <;> nlinarith [norm_nonneg e]

end Sample

section Protocol

open VSPSqrt

variable {Ω X Y : Type}

/-- Alice sends the bits `fs`, then Bob outputs `g bits ω y`. -/
def sendList : List (Ω → X → Bool) → (List Bool → Ω → Y → Bool) → Protocol Ω X Y
  | [], g => .outB (fun ω y => g [] ω y)
  | f :: fs, g => .alice f (sendList fs (fun v => g (false :: v)))
      (sendList fs (fun v => g (true :: v)))

lemma sendList_run (fs : List (Ω → X → Bool)) :
    ∀ (g : List Bool → Ω → Y → Bool) (ω : Ω) (x : X) (y : Y),
      (sendList fs g).run ω x y = g (fs.map (fun f => f ω x)) ω y := by
  induction fs with
  | nil => intro g ω x y; rfl
  | cons f fs ih =>
    intro g ω x y
    simp only [sendList, Protocol.run, ih, List.map_cons]
    cases f ω x <;> rfl

lemma sendList_cost (fs : List (Ω → X → Bool)) :
    ∀ g : List Bool → Ω → Y → Bool, (sendList fs g).cost = fs.length := by
  induction fs with
  | nil => intro g; rfl
  | cons f fs ih => intro g; simp [sendList, Protocol.cost, ih]; omega

lemma sendList_meas [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (fs : List (Ω → X → Bool)) (hf : ∀ f ∈ fs, Measurable (Function.uncurry f)) :
    ∀ g : List Bool → Ω → Y → Bool, (∀ v, Measurable (Function.uncurry (g v))) →
      (sendList fs g).IsMeasurable := by
  induction fs with
  | nil =>
    intro g hg
    exact hg []
  | cons f fs ih =>
    intro g hg
    refine ⟨hf f (by simp), ?_, ?_⟩
    · exact ih (fun f' hf' => hf f' (by simp [hf'])) _ (fun v => hg _)
    · exact ih (fun f' hf' => hf f' (by simp [hf'])) _ (fun v => hg _)

lemma getD_left {k : ℕ} (f g : Fin k → Bool) (i : Fin k) :
    (List.ofFn f ++ List.ofFn g).getD i false = f i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left]

lemma getD_right {k : ℕ} (f g : Fin k → Bool) (i : Fin k) :
    (List.ofFn f ++ List.ofFn g).getD (k + i) false = g i := by
  simp [List.getD_eq_getElem?_getD]

/-- The public randomness: two blocks of `k` samples. -/
abbrev Om (k n : ℕ) := (Fin k → Smp n) × (Fin k → Smp n)

/-- The statistic `⟨S_H v₁, v₂⟩`. -/
noncomputable def Tstat {k n : ℕ} (x : Vec n) (H : Submodule ℝ (Vec n)) (ω : Om k n) : ℝ :=
  inner ℝ (Sop H (∑ i, Xv x (ω.1 i))) (∑ j, Xv x (ω.2 j))

/-- Alice's messages. -/
noncomputable def fsA (k n : ℕ) : List (Om k n → Sphere n → Bool) :=
  List.ofFn (fun i : Fin k => fun (ω : Om k n) (x : Sphere n) => abit (ω.1 i) (x : Vec n)) ++
    List.ofFn (fun i : Fin k => fun (ω : Om k n) (x : Sphere n) => abit (ω.2 i) (x : Vec n))

/-- Bob's output. -/
noncomputable def gB (k n : ℕ) (l : List Bool) (ω : Om k n) (H : Submodule ℝ (Vec n)) : Bool :=
  decide (0 < inner ℝ (Sop H (∑ i : Fin k, sgnb (l.getD i false) • rvec (ω.1 i).1))
    (∑ i : Fin k, sgnb (l.getD (k + i) false) • rvec (ω.2 i).1))

/-- The protocol. -/
noncomputable def prot (k n : ℕ) : Protocol (Om k n) (Sphere n) (Submodule ℝ (Vec n)) :=
  sendList (fsA k n) (gB k n)

lemma prot_run (k n : ℕ) (ω : Om k n) (x : Sphere n) (H : Submodule ℝ (Vec n)) :
    (prot k n).run ω x H = decide (0 < Tstat (x : Vec n) H ω) := by
  simp only [prot, sendList_run, fsA, List.map_append, List.map_ofFn, gB, Tstat]
  congr 3
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [getD_left]; rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [getD_right]; rfl

lemma prot_cost (k n : ℕ) : (prot k n).cost = 2 * k := by
  simp [prot, sendList_cost, fsA]; ring

lemma measurable_starProj' (n : ℕ) :
    @Measurable _ _ _ (borel (Vec n →L[ℝ] Vec n))
      (fun H : Submodule ℝ (Vec n) => H.starProjection) :=
  comap_measurable _

lemma meas_abit {n : ℕ} (a : Smp n) : Measurable (fun x : Sphere n => abit a (x : Vec n)) := by
  apply measurable_to_bool
  have : (fun x : Sphere n => abit a (x : Vec n)) ⁻¹' {true} =
      {x : Sphere n | Kc * dith 128 a.2 < inner ℝ (rvec a.1) (x : Vec n)} := by
    ext x; simp [abit]
  rw [this]
  exact measurableSet_lt measurable_const
    ((continuous_const.inner continuous_subtype_val).measurable)

lemma prot_meas (k n : ℕ) : (prot k n).IsMeasurable := by
  apply sendList_meas
  · intro f hf
    simp only [fsA, List.mem_append, List.mem_ofFn] at hf
    rcases hf with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact measurable_from_prod_countable_right (fun ω => meas_abit (ω.1 i))
    · exact measurable_from_prod_countable_right (fun ω => meas_abit (ω.2 i))
  · intro l
    apply measurable_from_prod_countable_right
    intro ω
    let _ : MeasurableSpace (Vec n →L[ℝ] Vec n) := borel _
    have : BorelSpace (Vec n →L[ℝ] Vec n) := ⟨rfl⟩
    set v1 : Vec n := ∑ i : Fin k, sgnb (l.getD i false) • rvec (ω.1 i).1
    set v2 : Vec n := ∑ i : Fin k, sgnb (l.getD (k + i) false) • rvec (ω.2 i).1
    have hc : Continuous (fun L : Vec n →L[ℝ] Vec n => inner ℝ ((2 : ℝ) • L v1 - v1) v2) := by
      have : Continuous (fun L : Vec n →L[ℝ] Vec n => L v1) :=
        (ContinuousLinearMap.apply ℝ (Vec n) v1).continuous
      exact ((this.const_smul (2 : ℝ)).sub continuous_const).inner continuous_const
    have hm : Measurable (fun H : Submodule ℝ (Vec n) => inner ℝ (Sop H v1) v2) := by
      have : (fun H : Submodule ℝ (Vec n) => inner ℝ (Sop H v1) v2) =
          (fun L : Vec n →L[ℝ] Vec n => inner ℝ ((2 : ℝ) • L v1 - v1) v2) ∘
            (fun H : Submodule ℝ (Vec n) => H.starProjection) := by
        funext H; simp [Sop_apply]
      rw [this]
      exact hc.measurable.comp (measurable_starProj' n)
    apply measurable_to_bool
    simp only [Function.uncurry_apply_pair, gB]
    have : (fun H : Submodule ℝ (Vec n) => decide (0 < inner ℝ (Sop H v1) v2)) ⁻¹' {true} =
        {H | 0 < inner ℝ (Sop H v1) v2} := by ext H; simp
    rw [this]
    exact measurableSet_lt measurable_const hm

end Protocol

section Final

open VSPSqrt MeasureTheory

/-- The constant in `k = ⌈A √n⌉`. -/
noncomputable def Acon : ℝ := 4000000

lemma frac_bound {k n : ℕ} (hn : 1 ≤ n) (hk : Acon * Real.sqrt n ≤ k) :
    ((k : ℝ) ^ 2 * n + 2 * (k : ℝ) ^ 3) / ((k : ℝ) ^ 2 * (7 / 4096)) ^ 2 ≤ 1 / 3 := by
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  unfold Acon at hk
  have hkA : 4000000 ≤ (k : ℝ) := by nlinarith
  have hk0 : 0 < (k : ℝ) := by linarith
  have hsq : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hkn : 4000000 ^ 2 * (n : ℝ) ≤ (k : ℝ) ^ 2 := by
    rw [← hsq]; nlinarith [Real.sqrt_nonneg n]
  have e : ((k : ℝ) ^ 2 * (7 / 4096)) ^ 2 = 49 / 16777216 * (k : ℝ) ^ 4 := by ring
  rw [e, div_le_iff₀ (by positivity)]
  have h1 : 4000000 ^ 2 * ((k : ℝ) ^ 2 * n) ≤ (k : ℝ) ^ 4 := by nlinarith
  have h2 : 4000000 * (2 * (k : ℝ) ^ 3) ≤ 2 * (k : ℝ) ^ 4 := by nlinarith
  nlinarith

lemma bad_frac {k n : ℕ} (hn : 1 ≤ n) (hk : Acon * Real.sqrt n ≤ k) (x : Vec n) (hx : ‖x‖ = 1)
    (H : Submodule ℝ (Vec n)) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (hSx : Sop H x = ε • x) :
    ((Finset.univ.filter (fun ω : Om k n => ε * Tstat x H ω ≤ 0)).card : ℝ) /
      Fintype.card (Om k n) ≤ 1 / 3 := by
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hk1 : (1 : ℝ) ≤ k := by unfold Acon at hk; nlinarith
  set I := inner ℝ (Sop H (uv x)) (uv x) with hI
  have hsig := signal x hx H ε hε hSx
  have hmean := mean_T (Xv x) (uv x) (fun c => inner_uv x c) (Sop H) (Sop_symm H) k
  have hsq := sq_T (Xv x) (uv x) (fun c => inner_uv x c) (F1 x) (F2 x) (Sop H) (Sop_symm H)
    (Sop_norm H) k
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  set m := ε * ((k : ℝ) ^ 2 * I) with hm_def
  have hm : (k : ℝ) ^ 2 * (7 / 4096) ≤ m := by
    rw [hm_def, show ε * ((k : ℝ) ^ 2 * I) = (k : ℝ) ^ 2 * (ε * I) by ring]
    exact mul_le_mul_of_nonneg_left hsig (by positivity)
  have hmpos : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hc := cheb (fun ω : Om k n => ε * Tstat x H ω) m ((k : ℝ) ^ 2 * n + 2 * (k : ℝ) ^ 3)
    hmpos (by rw [avg_const_mul]; unfold Tstat; rw [hmean])
    (by
      have : (fun ω : Om k n => (ε * Tstat x H ω) ^ 2) = fun ω => Tstat x H ω ^ 2 := by
        funext ω; rw [mul_pow, hε2, one_mul]
      rw [this]; unfold Tstat
      refine hsq.trans (le_of_eq ?_)
      rw [hm_def, mul_pow, hε2]; ring)
  refine hc.trans ?_
  refine le_trans ?_ (frac_bound hn hk)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ (by positivity) hm 2

lemma meas_le {k n : ℕ} (p : Om k n → Prop) [DecidablePred p]
    (h : ((Finset.univ.filter p).card : ℝ) / Fintype.card (Om k n) ≤ 1 / 3) :
    (PMF.uniformOfFintype (Om k n)).toMeasure {ω | p ω} ≤ 1 / 3 := by
  rw [PMF.toMeasure_uniformOfFintype_apply _ (Set.to_countable _).measurableSet]
  simp only [Set.coe_ofPred, Fintype.card_subtype]
  have hpos : (0 : ℝ) < Fintype.card (Om k n) := by exact_mod_cast Fintype.card_pos
  have h3 : 3 * (Finset.univ.filter p).card ≤ Fintype.card (Om k n) := by
    rw [div_le_iff₀ hpos] at h
    exact_mod_cast (by linarith : (3 : ℝ) * (Finset.univ.filter p).card ≤ Fintype.card (Om k n))
  rw [ENNReal.div_le_iff (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
  calc ((Finset.univ.filter p).card : ENNReal) = 3⁻¹ * (3 * (Finset.univ.filter p).card) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 3⁻¹ * (Fintype.card (Om k n) : ENNReal) := by
        gcongr; exact_mod_cast h3
    _ = 1 / 3 * (Fintype.card (Om k n) : ENNReal) := by rw [one_div]

lemma solves {k n : ℕ} (hn : 1 ≤ n) (hk : Acon * Real.sqrt n ≤ k) :
    SolvesVSP (PMF.uniformOfFintype (Om k n)).toMeasure (prot k n) := by
  intro x H _
  have hx : ‖(x : Vec n)‖ = 1 := norm_eq_of_mem_sphere x
  constructor
  · intro hxH
    have hSx : Sop H (x : Vec n) = (1 : ℝ) • (x : Vec n) := by
      rw [one_smul]; exact Sop_of_mem H _ hxH
    have := meas_le _ (bad_frac hn hk (x : Vec n) hx H 1 (Or.inl rfl) hSx)
    refine le_trans (le_of_eq ?_) this
    congr 1; ext ω; simp [prot_run]
  · intro hxH
    have hSx : Sop H (x : Vec n) = (-1 : ℝ) • (x : Vec n) := Sop_of_mem_perp H _ hxH
    have := meas_le _ (bad_frac hn hk (x : Vec n) hx H (-1) (Or.inr rfl) hSx)
    refine le_trans (measure_mono ?_) this
    intro ω hω
    simp only [Set.mem_ofPred_eq, prot_run, decide_eq_true_eq] at hω ⊢
    linarith

end Final

end VSPSqrt.RazAux

open VSPSqrt VSPSqrt.RazAux in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Even n → 2 ≤ n → (R13 n : ℝ) ≤ C * Real.sqrt n := by
  refine ⟨2 * (Acon + 1), by norm_num [Acon], ?_⟩
  intro n _ hn2
  have hn : 1 ≤ n := by omega
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  set k := ⌈Acon * Real.sqrt n⌉₊ with hk_def
  have hk : Acon * Real.sqrt n ≤ k := Nat.le_ceil _
  have hR : R13 n ≤ 2 * k := by
    apply Nat.sInf_le
    exact ⟨Om k n, inferInstance, (PMF.uniformOfFintype (Om k n)).toMeasure, inferInstance,
      prot k n, prot_meas k n, (prot_cost k n).le, solves hn hk⟩
  have hA : 0 ≤ Acon * Real.sqrt n := by unfold Acon; positivity
  have hk2 : (k : ℝ) < Acon * Real.sqrt n + 1 := Nat.ceil_lt_add_one hA
  calc (R13 n : ℝ) ≤ 2 * k := by exact_mod_cast hR
    _ ≤ 2 * (Acon * Real.sqrt n + 1) := by linarith
    _ ≤ 2 * (Acon + 1) * Real.sqrt n := by nlinarith
