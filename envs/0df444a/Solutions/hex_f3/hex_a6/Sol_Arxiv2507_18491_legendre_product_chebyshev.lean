-- Prove2me | solution 1 for Arxiv2507_18491.legendre_product_chebyshev
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T02:49:28.966374+00:00
-- url     : https://prove2.me/submissions/2ebbf5b5-9662-43b4-afef-6db6b3099eb1

import Mathlib
import Definitions.hex_6c.hex_7d.Def_Arxiv2507_18491_Basic

open Polynomial

namespace Sol_FMM_chebyshev
open Arxiv2507_18491

lemma chebT_zero (x : ℂ) : chebT 0 x = 1 := by simp [chebT]
lemma chebT_one (x : ℂ) : chebT 1 x = x := by simp [chebT]
lemma chebT_add_two (n : ℕ) (x : ℂ) :
    chebT (n + 2) x = 2 * x * chebT (n + 1) x - chebT n x := by
  unfold chebT
  have h := Polynomial.Chebyshev.T_add_two ℂ (n : ℤ)
  push_cast
  rw [h]; simp

lemma chebT_mul_le (i s : ℕ) (h : s ≤ i) (x : ℂ) :
    2 * chebT i x * chebT s x = chebT (i + s) x + chebT (i - s) x := by
  unfold chebT
  have := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.T_mul_T ℂ (i : ℤ) (s : ℤ))
  simp only [eval_mul, eval_add, eval_ofNat] at this
  rw [this]; push_cast [h]; ring_nf

lemma chebT_mul_lt (i s : ℕ) (h : i < s) (x : ℂ) :
    2 * chebT i x * chebT s x = chebT (i + s) x + chebT (s - i) x := by
  unfold chebT
  have := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.T_mul_T ℂ (i : ℤ) (s : ℤ))
  simp only [eval_mul, eval_add, eval_ofNat] at this
  rw [this]
  have e : ((i : ℤ) - s) = -((s - i : ℕ) : ℤ) := by push_cast [h.le]; ring
  rw [e, Polynomial.Chebyshev.T_neg]; push_cast; ring_nf

/-- the coefficient map of multiplication by `2x` in the Chebyshev basis -/
def sh (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => c 1
  | 1 => 2 * c 0 + c 2
  | (s + 2) => c (s + 1) + c (s + 3)

lemma shift_sum (c : ℕ → ℂ) (x : ℂ) (M : ℕ) :
    ∑ s ∈ Finset.range (M + 1), c s * (2 * x * chebT s x) =
      ∑ t ∈ Finset.range (M + 2), sh c t * chebT t x - c (M + 1) * chebT M x
        - c (M + 2) * chebT (M + 1) x := by
  induction M with
  | zero => simp [Finset.sum_range_succ, sh, chebT_zero, chebT_one]; ring
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (M + 2)]
    have h1 : sh c (M + 2) = c (M + 1) + c (M + 3) := rfl
    have h2 := chebT_add_two M x
    rw [h1, h2]
    simp only [show M + 1 + 1 = M + 2 from rfl, show M + 1 + 2 = M + 3 from rfl]
    ring

lemma C_zero_of_lt (a b : ℂ) : ∀ n s : ℕ, n < s → chebShiftCoeff a b n s = 0
  | 0, s, h => by simp [chebShiftCoeff]; omega
  | 1, s, h => by rw [chebShiftCoeff, if_neg (by omega), if_neg (by omega)]
  | n + 2, s, h => by
    rw [chebShiftCoeff]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]

lemma C_rec (a b : ℂ) (n s : ℕ) :
    chebShiftCoeff a b (n + 2) s =
      a * sh (chebShiftCoeff a b (n + 1)) s + 2 * b * chebShiftCoeff a b (n + 1) s
        - chebShiftCoeff a b n s := by
  rcases s with _ | _ | s
  · rw [chebShiftCoeff]; simp [sh]
  · rw [chebShiftCoeff]
    rcases n with _ | n
    · simp [sh, chebShiftCoeff]; ring
    · simp [sh]; ring
  · rw [chebShiftCoeff]
    simp only [sh]
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases e2 : s + 2 = n + 2
    · have hsn : s = n := by omega
      subst hsn
      rw [if_pos rfl, C_zero_of_lt a b (s + 1) (s + 3) (by omega),
        C_zero_of_lt a b (s + 1) (s + 2) (by omega), C_zero_of_lt a b s (s + 2) (by omega)]
      ring
    rw [if_neg e2]
    by_cases e1 : s + 2 = n + 1
    · obtain rfl : n = s + 1 := by omega
      rw [if_pos e1, C_zero_of_lt a b (s + 1) (s + 2) (by omega)]
      simp only [show s + 1 + 1 = s + 2 from rfl]
      rw [C_zero_of_lt a b (s + 2) (s + 3) (by omega)]
      ring
    rw [if_neg e1]
    by_cases e0 : s + 2 ≤ n
    · rw [if_pos e0]
      simp only [show s + 2 - 1 = s + 1 from rfl, show s + 2 + 1 = s + 3 from rfl]
    · rw [if_neg e0, C_zero_of_lt a b (n + 1) (s + 1) (by omega),
        C_zero_of_lt a b (n + 1) (s + 3) (by omega), C_zero_of_lt a b (n + 1) (s + 2) (by omega),
        C_zero_of_lt a b n (s + 2) (by omega)]
      ring

lemma chebT_affine (a b x : ℂ) (n : ℕ) :
    chebT n (a * x + b) =
      ∑ s ∈ Finset.range (n + 1), chebShiftCoeff a b n s * chebT s x := by
  have key : ∀ n, (chebT n (a * x + b) =
      ∑ s ∈ Finset.range (n + 1), chebShiftCoeff a b n s * chebT s x) ∧
      (chebT (n + 1) (a * x + b) =
      ∑ s ∈ Finset.range (n + 2), chebShiftCoeff a b (n + 1) s * chebT s x) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [chebShiftCoeff, chebT_zero]
      · simp [Finset.sum_range_succ, chebShiftCoeff, chebT_zero, chebT_one]; ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨h0, h1⟩ := ih
      rw [show n + 1 + 1 = n + 2 from rfl, chebT_add_two, h1, h0]
      simp only [C_rec]
      have hs := shift_sum (chebShiftCoeff a b (n + 1)) x (n + 1)
      rw [C_zero_of_lt a b (n + 1) (n + 1 + 1) (by omega),
        C_zero_of_lt a b (n + 1) (n + 1 + 2) (by omega)] at hs
      simp only [zero_mul, sub_zero] at hs
      have e1 : ∑ s ∈ Finset.range (n + 1 + 2), chebShiftCoeff a b (n + 1) s * chebT s x =
          ∑ s ∈ Finset.range (n + 2), chebShiftCoeff a b (n + 1) s * chebT s x := by
        rw [Finset.sum_range_succ _ (n + 2), C_zero_of_lt a b (n + 1) (n + 2) (by omega)]
        simp
      have e0 : ∑ s ∈ Finset.range (n + 1 + 2), chebShiftCoeff a b n s * chebT s x =
          ∑ s ∈ Finset.range (n + 1), chebShiftCoeff a b n s * chebT s x := by
        rw [Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ _ (n + 1),
          C_zero_of_lt a b n (n + 2) (by omega), C_zero_of_lt a b n (n + 1) (by omega)]
        simp
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [show n + 1 + 2 = n + 1 + 2 from rfl] at hs
      simp only [mul_assoc, ← Finset.mul_sum] at e1 e0 hs ⊢
      rw [e1, e0, ← hs]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl (fun s _ => by ring)
  exact (key n).1


lemma cos_two_of_sin (beta : ℂ) (krho k : ℝ) (hk : 0 < k)
    (hsb : Complex.sin beta = (krho : ℂ) / k) :
    Complex.cos (2 * beta) = 1 - 2 * (krho : ℂ) ^ 2 / (k : ℂ) ^ 2 := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h1 := Complex.sin_sq_add_cos_sq beta
  rw [Complex.cos_two_mul]
  rw [hsb] at h1
  have : Complex.cos beta ^ 2 = 1 - ((krho : ℂ) / k) ^ 2 := by linear_combination h1
  rw [this]; field_simp; ring

end Sol_FMM_chebyshev

open MeasureTheory Filter Topology

open Arxiv2507_18491 in
theorem solution (k k' : ℝ) (hk : 0 < k) (hk' : 0 < k') (hkk : k ≤ k')
    (krho : ℝ) (hkrho : 0 ≤ krho) (beta beta' : ℂ)
    (hsb : Complex.sin beta = (krho : ℂ) / k) (hcb : Complex.cos beta = vkz k krho / k)
    (hsb' : Complex.sin beta' = (krho : ℂ) / k') (hcb' : Complex.cos beta' = vkz k' krho / k') :
    Complex.cos (2 * beta) = 1 - 2 * (krho : ℂ) ^ 2 / (k : ℂ) ^ 2 ∧
    Complex.cos (2 * beta') = 1 - 2 * (krho : ℂ) ^ 2 / (k' : ℂ) ^ 2 ∧
    Complex.cos (2 * beta') =
      1 - ((k / k' : ℝ) : ℂ) ^ 2 + ((k / k' : ℝ) : ℂ) ^ 2 * Complex.cos (2 * beta) ∧
    (∀ j : ℕ, chebT j (Complex.cos (2 * beta')) =
      ∑ s ∈ Finset.range (j + 1),
        chebShiftCoeff (((k / k' : ℝ) : ℂ) ^ 2) (1 - ((k / k' : ℝ) : ℂ) ^ 2) j s *
          chebT s (Complex.cos (2 * beta))) ∧
    (∀ (n nu : ℕ) (m mu : ℤ), |m| ≤ n → |mu| ≤ nu → ∀ (B1 B2 : ℕ → ℂ) (p1 p2 : ℂ),
      p1 = sgnPow m * tauLeg n m.natAbs beta *
        ∑ i ∈ Finset.range (Kn n m.natAbs + 1), B1 i * chebT i (Complex.cos (2 * beta)) →
      p2 = sgnPow mu * tauLeg nu mu.natAbs beta' *
        ∑ j ∈ Finset.range (Kn nu mu.natAbs + 1), B2 j * chebT j (Complex.cos (2 * beta')) →
      p1 * p2 = sgnPow m * sgnPow mu * tauLeg n m.natAbs beta * tauLeg nu mu.natAbs beta' *
        ∑ i ∈ Finset.range (Kn n m.natAbs + 1), ∑ j ∈ Finset.range (Kn nu mu.natAbs + 1),
          B1 i * B2 j * chebT i (Complex.cos (2 * beta)) * chebT j (Complex.cos (2 * beta')) ∧
      p1 * p2 = sgnPow m * sgnPow mu * tauLeg n m.natAbs beta * tauLeg nu mu.natAbs beta' *
        ∑ i ∈ Finset.range (Kn n m.natAbs + 1), ∑ j ∈ Finset.range (Kn nu mu.natAbs + 1),
          ∑ l ∈ Finset.range (j + 1),
            B1 i * B2 j *
              chebShiftCoeff (((k / k' : ℝ) : ℂ) ^ 2) (1 - ((k / k' : ℝ) : ℂ) ^ 2) j l *
                chebT i (Complex.cos (2 * beta)) * chebT l (Complex.cos (2 * beta))) := by
  have e1 := Sol_FMM_chebyshev.cos_two_of_sin beta krho k hk hsb
  have e2 := Sol_FMM_chebyshev.cos_two_of_sin beta' krho k' hk' hsb'
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hk0' : (k' : ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
  have e3 : Complex.cos (2 * beta') =
      1 - ((k / k' : ℝ) : ℂ) ^ 2 + ((k / k' : ℝ) : ℂ) ^ 2 * Complex.cos (2 * beta) := by
    rw [e1, e2]; push_cast; field_simp; ring
  have e4 : ∀ j : ℕ, chebT j (Complex.cos (2 * beta')) =
      ∑ s ∈ Finset.range (j + 1),
        chebShiftCoeff (((k / k' : ℝ) : ℂ) ^ 2) (1 - ((k / k' : ℝ) : ℂ) ^ 2) j s *
          chebT s (Complex.cos (2 * beta)) := by
    intro j
    rw [e3, show 1 - ((k / k' : ℝ) : ℂ) ^ 2 + ((k / k' : ℝ) : ℂ) ^ 2 * Complex.cos (2 * beta)
      = ((k / k' : ℝ) : ℂ) ^ 2 * Complex.cos (2 * beta) + (1 - ((k / k' : ℝ) : ℂ) ^ 2) by ring]
    exact Sol_FMM_chebyshev.chebT_affine _ _ _ j
  refine ⟨e1, e2, e3, e4, ?_⟩
  intro n nu m mu _ _ B1 B2 p1 p2 hp1 hp2
  have h5 : p1 * p2 = sgnPow m * sgnPow mu * tauLeg n m.natAbs beta * tauLeg nu mu.natAbs beta' *
      ∑ i ∈ Finset.range (Kn n m.natAbs + 1), ∑ j ∈ Finset.range (Kn nu mu.natAbs + 1),
        B1 i * B2 j * chebT i (Complex.cos (2 * beta)) * chebT j (Complex.cos (2 * beta')) := by
    rw [hp1, hp2]
    rw [show ∀ (A B C D : ℂ), A * C * (B * D) = A * B * (C * D) from fun A B C D => by ring]
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  refine ⟨h5, ?_⟩
  rw [h5]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [e4 j, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => by ring)
