-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.unit_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:01:19.479046+00:00
-- url     : https://prove2.me/submissions/fc0ebfde-0a5a-479e-a306-4a918d794a98

import Mathlib

namespace RLT136UG

/-- Prop 3.3 unit calculation: no unit `w = (a + b√17)/2` with `1 < w < 4 + √17`. -/
theorem unit_gap (a b : ℤ) (hpar : a ≡ b [ZMOD 2])
    (hn : a ^ 2 - 17 * b ^ 2 = 4 ∨ a ^ 2 - 17 * b ^ 2 = -4)
    (h1 : 1 < ((a : ℝ) + b * Real.sqrt 17) / 2)
    (h2 : ((a : ℝ) + b * Real.sqrt 17) / 2 < 4 + Real.sqrt 17) : False := by
  set s := Real.sqrt 17 with hs
  have hs2 : s ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs4 : 4 < s := by
    rw [hs, show (4:ℝ) = Real.sqrt 16 by rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5 : s < 5 := by
    rw [hs, show (5:ℝ) = Real.sqrt 25 by rw [show (25:ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set w : ℝ := ((a : ℝ) + b * s) / 2
  set w' : ℝ := ((a : ℝ) - b * s) / 2
  have hww : w * w' = 1 ∨ w * w' = -1 := by
    have : w * w' = ((a : ℝ) ^ 2 - 17 * (b : ℝ) ^ 2) / 4 := by
      simp only [w, w']; rw [← hs2]; ring
    rcases hn with h | h
    · left; rw [this]; have : ((a : ℝ) ^ 2 - 17 * (b : ℝ) ^ 2) = 4 := by exact_mod_cast h
      rw [this]; norm_num
    · right; rw [this]; have : ((a : ℝ) ^ 2 - 17 * (b : ℝ) ^ 2) = -4 := by exact_mod_cast h
      rw [this]; norm_num
  have hdiff : (b : ℝ) * s = w - w' := by simp only [w, w']; ring
  have hwpos : 0 < w := by linarith
  -- |w'| < 1
  have hw'abs : w' < 1 ∧ -1 < w' := by
    rcases hww with h | h
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  -- 0 < b s < 2 s
  have hb0 : 0 < (b : ℝ) * s := by rw [hdiff]; linarith [hw'abs.1]
  have hb2 : (b : ℝ) * s < 2 * s := by
    rw [hdiff]
    rcases hww with h | h
    · -- w' = 1/w, w - 1/w < ε₀ - ε₀⁻¹ = 8 < 2s
      have : w - w' < 8 := by nlinarith
      linarith
    · -- w' = -1/w, w + 1/w < ε₀ + ε₀⁻¹ = 2s for 1 < w < ε₀
      -- (w - ε₀)(w - ε₀⁻¹) < 0 i.e. w² + 1 < 2 s w, with ε₀⁻¹ = s - 4
      have hk : (w - (4 + s)) * (w - (s - 4)) < 0 := by
        apply mul_neg_of_neg_of_pos <;> linarith
      have : w ^ 2 + 1 < 2 * s * w := by nlinarith
      have : w - w' = (w ^ 2 + 1) / w := by
        field_simp; nlinarith
      rw [this, div_lt_iff₀ hwpos]; linarith
  have hspos : 0 < s := by linarith
  have hbpos : (0 : ℝ) < b := by
    by_contra h; push Not at h; nlinarith
  have hblt : (b : ℝ) < 2 := by
    by_contra h; push Not at h; nlinarith
  have hb : b = 1 := by
    have : (0 : ℤ) < b := by exact_mod_cast hbpos
    have : b < 2 := by exact_mod_cast hblt
    omega
  subst hb
  have : a ^ 2 = 21 ∨ a ^ 2 = 13 := by omega
  have ha : -5 ≤ a ∧ a ≤ 5 := by
    have h21 : a ^ 2 ≤ 21 := by omega
    constructor <;> nlinarith
  obtain ⟨hl, hu⟩ := ha
  interval_cases a <;> omega

/-- Prop 3.3 trace calculation: a norm-one noncentral quaternion has both trace embeddings in
`(-2, 2)`, which forces `b = 0` and `t = a/2 ∈ {-1, 0, 1}`. -/
theorem trace_small (a b : ℤ) (hpar : a ≡ b [ZMOD 2])
    (h1 : |((a : ℝ) + b * Real.sqrt 17) / 2| < 2)
    (h2 : |((a : ℝ) - b * Real.sqrt 17) / 2| < 2) :
    b = 0 ∧ (a = -2 ∨ a = 0 ∨ a = 2) := by
  have hs2 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs4 : 4 < Real.sqrt 17 := by
    rw [show (4:ℝ) = Real.sqrt 16 by rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [abs_lt] at h1 h2
  have hb : |(b : ℝ)| * Real.sqrt 17 < 4 := by
    rcases abs_cases (b : ℝ) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hb0 : b = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(b : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    nlinarith
  subst hb0
  refine ⟨rfl, ?_⟩
  simp at h1
  have hlo : (-4 : ℝ) < a := by linarith [h1.1]
  have hhi : (a : ℝ) < 4 := by linarith [h1.2]
  have : -4 < a := by exact_mod_cast hlo
  have : a < 4 := by exact_mod_cast hhi
  have : a % 2 = 0 := by simpa [Int.ModEq] using hpar
  omega

/-- Prop 3.3 local calculation at `Q`: determinant-one units of the standard Eichler order of
level `2^m`, `m ≥ 2`, are upper triangular mod 4 with diagonal product 1, hence trace ≡ 2 mod 4. -/
theorem diag_sum_mod_four : ∀ x y : ZMod 4, x * y = 1 → x + y = 2 := by decide

/-- Prop 3.3 mass formula arithmetic: `(1/2)(1/3)2^m(1 + 1/N(Q)) = 2^(m-2)` with `N(Q) = 2`. -/
theorem mass_arith (m : ℕ) (hm : 2 ≤ m) :
    (1 / 2 : ℚ) * (1 / 3) * 2 ^ m * (1 + 1 / 2) = 2 ^ (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2 + k - 2 = k by omega, pow_add]; ring

end RLT136UG

theorem solution (a b : ℤ) (hpar : a ≡ b [ZMOD 2])
    (hn : a ^ 2 - 17 * b ^ 2 = 4 ∨ a ^ 2 - 17 * b ^ 2 = -4)
    (h1 : 1 < ((a : ℝ) + b * Real.sqrt 17) / 2)
    (h2 : ((a : ℝ) + b * Real.sqrt 17) / 2 < 4 + Real.sqrt 17) : False :=
  RLT136UG.unit_gap a b hpar hn h1 h2
