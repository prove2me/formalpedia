-- Prove2me | solution 1 for RecGaussColoring.Main.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:14:11.403+00:00
-- url     : https://prove2.me/submissions/a7658de2-bfba-44df-8987-4f9449d89d47

import Definitions.hex_30.hex_87.Def_RecGaussColoring_Main_Parameters

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RGCLemma31
open RecGaussColoring.Main

/-- The polynomial identity behind `H_φ² − 9(1+c)/(1+4c)·W = …·X·Y` (cleared of denominators). -/
lemma poly_id (a s y t c u : ℝ) (hs : s ^ 2 = 1 - a ^ 2)
    (ht : t ^ 2 = 1 - (-a/2 + u/2*s*y) ^ 2) (hu : u ^ 2 = 3) :
    4 * ((3/2) * (1+4*c) * s - 3*(1+c)*s + 3*(1+c)*t) ^ 2
      - 9 * (1+4*c) * (4*(1+c)*s^2*(t - (s/2 + u/2*a*y))^2 + 3*c*s^2 - 3*(1+c)*s^2*y^2)
    = 36*(1+c) * (1 + a*(-a/2 + u/2*s*y) - s*t) *
        (2 + 8*c + 6*c*a*(-a/2 + u/2*s*y) - (1+7*c)*(1 + a*(-a/2 + u/2*s*y) - s*t)) := by
  linear_combination (36*(c + 1)*(3*c*s^2 + c + 1)) * ht
    + (-9*(c + 1)*(-a^2*c - a^2 + 2*a*c*s*u*y + 2*a*s*u*y + 3*c*s^2*u^2*y^2 + 4*c*s^2
        - 16*c*s*t + 4*c*u^2*y^2 - 12*c*y^2 + s^2 - 4*s*t + u^2*y^2 - 3*y^2)) * hs
    + (9*y^2*(a - 1)*(a + 1)*(c + 1)*(4*c + 1)) * hu

lemma cs (x1 x2 y1 y2 : ℝ) :
    x1 * y1 + x2 * y2 ≤ Real.sqrt (x1^2 + x2^2) * Real.sqrt (y1^2 + y2^2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  nlinarith [sq_nonneg (x1*y2 - x2*y1)]

lemma sumsq (a s y u : ℝ) (hs : s ^ 2 = 1 - a ^ 2) (hu : u ^ 2 = 3) :
    (-a/2 + u/2*s*y) ^ 2 + (s/2 + u/2*a*y) ^ 2 = 1/4 + 3/4 * y^2 := by
  linear_combination (1/4 + 3/4*y^2) * hs + (y^2*(a^2+s^2)/4) * hu

lemma mu_coef_pos (c : ℝ) (hc : 0 < c) (hcD : c < cDagger) :
    Real.sqrt (5+3*c) < 3 * Real.sqrt ((1+c)/(1+4*c)) := by
  have h97 : 12*c + 7 < Real.sqrt 97 := by unfold cDagger at hcD; linarith
  have hsq : (12*c+7)^2 < 97 := by
    have := (Real.lt_sqrt (by positivity)).1 h97; linarith
  have h3 : 3 * Real.sqrt ((1+c)/(1+4*c)) = Real.sqrt (9 * ((1+c)/(1+4*c))) := by
    rw [Real.sqrt_mul (by norm_num), show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h3]
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [show 9*((1+c)/(1+4*c)) = 9*(1+c)/(1+4*c) by ring, lt_div_iff₀ (by positivity)]
  nlinarith

/-- The core inequality `stuff ≥ μ(c)` in plain variables. -/
lemma second (c a lam y u s b A t P Q κ r : ℝ) (hc : 0 < c) (hcD : c < cDagger)
    (hu : u ^ 2 = 3) (hs2 : s ^ 2 = 1 - a ^ 2) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hb : b = -a/2 + u/2*s*y) (hA : A = s/2 + u/2*a*y)
    (ht2 : t ^ 2 = 1 - b ^ 2) (ht0 : 0 < t)
    (ha2' : a ^ 2 ≤ (1+4*c)/(4*(1+c))) (hy2' : y ^ 2 * (1+c) ≤ c)
    (hl0 : 0 ≤ lam) (hP : P = 5+3*c-lam^2) (hP0 : 0 ≤ P) (hQ : Q = c/(1+c)-y^2)
    (hκ : κ = 3*(1+c)/(1+4*c)) (hr : r = (1+c)/(1+4*c)) :
    mu c ≤ 3/2 - κ + κ * t / s - lam * (t - A) - u/2 * (Real.sqrt P * Real.sqrt Q) := by
  have hc1 : 0 < 1 + c := by linarith only [hc]
  have hc4 : 0 < 1 + 4*c := by linarith only [hc]
  have hQ0 : 0 ≤ Q := by
    rw [hQ, sub_nonneg, le_div_iff₀ hc1]; linarith only [hy2']
  have hsum : b ^ 2 + A ^ 2 = 1/4 + 3/4 * y^2 := by
    rw [hb, hA]; exact sumsq a s y u hs2 hu
  have hyL : 4*(1+c)*(1/4 + 3/4 * y^2) ≤ 1 + 4*c := by linarith only [hy2']
  have hb2 : 4*(1+c)*b ^ 2 ≤ 1 + 4*c := by
    have : 4*(1+c)*b ^ 2 = 4*(1+c)*(1/4 + 3/4 * y^2) - 4*(1+c)*A^2 := by rw [← hsum]; ring
    nlinarith only [this, hyL, mul_nonneg hc1.le (sq_nonneg A)]
  have ha2 : 4*(1+c)*a ^ 2 ≤ 1 + 4*c := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 4*(1+c))).1 ha2'; linarith only [this]
  have ht2lo' : 3 ≤ 4*(1+c)*t^2 := by rw [ht2]; linarith only [hb2]
  -- H ≥ 0
  have hts : t ≤ t / s := le_div_self ht0.le hs0 hs1
  have hκpos : 0 < κ := by rw [hκ]; positivity
  have hH0 : 0 ≤ 3/2 - κ + κ * t / s := by
    have h1 : 1 - 2*c ≤ 2*(1+c)*t := by
      by_contra hcon
      push Not at hcon
      have h0 : 0 ≤ 2*(1+c)*t := by positivity
      have := mul_lt_mul'' hcon hcon h0 h0
      have hc2 : c < 2 := by
        have : Real.sqrt 97 < 10 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        unfold cDagger at hcD; linarith only [this, hcD]
      have h6 := mul_le_mul_of_nonneg_left ht2lo' hc1.le
      have h7 := mul_nonneg (by linarith only [hc2] : (0:ℝ) ≤ 2 - c) hc4.le
      nlinarith only [this, h6, h7]
    have h2 : κ * t ≤ κ * t / s := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hts hκpos.le
    have h3 : 0 ≤ 3/2 - κ + κ * t := by
      rw [hκ]
      have : 3/2 - 3*(1+c)/(1+4*c) + 3*(1+c)/(1+4*c) * t
          = (3*(2*(1+c)*t - (1-2*c)))/(2*(1+4*c)) := by field_simp; ring
      rw [this]; apply div_nonneg _ (by positivity); linarith only [h1]
    linarith only [h2, h3]
  -- X, Y ≥ 0
  have ha1 : a^2 ≤ 1 := by linarith only [sq_nonneg s, hs2]
  have hb1 : b^2 ≤ 1 := by linarith only [sq_nonneg t, ht2]
  have hab1 : a * b ≤ 1 := by nlinarith only [sq_nonneg (a - b), ha1, hb1]
  have hab2 : -1 ≤ a * b := by nlinarith only [sq_nonneg (a + b), ha1, hb1]
  have hst0 : 0 ≤ s * t := by positivity
  have hX0 : 0 ≤ 1 + a*b - s*t := by
    have hsq : (s*t)^2 ≤ (1 + a*b)^2 := by
      have : (s*t)^2 = (1-a^2)*(1-b^2) := by rw [mul_pow, hs2, ht2]
      rw [this]; nlinarith only [sq_nonneg (a+b)]
    have := (pow_le_pow_iff_left₀ hst0 (by linarith only [hab2]) two_ne_zero).1 hsq
    linarith only [this]
  have hY0 : 0 ≤ 2 + 8*c + 6*c*a*b - (1+7*c)*(1 + a*b - s*t) := by
    have h1 : (1+7*c)*(1 + a*b - s*t) ≤ (1+7*c)*(1+a*b) :=
      mul_le_mul_of_nonneg_left (by linarith only [hst0]) (by linarith only [hc])
    have h2 : 0 ≤ (1+c)*(1-a*b) := mul_nonneg hc1.le (by linarith only [hab1])
    linarith only [h1, h2]
  -- H² ≥ 9 r W
  have hpoly := poly_id a s y t c u hs2 (by rw [← hb]; exact ht2) hu
  rw [← hb, ← hA] at hpoly
  have hW0 : 0 ≤ (t - A)^2 + 3/4 * Q := by positivity
  have hHW : 9 * r * ((t - A)^2 + 3/4 * Q) ≤ (3/2 - κ + κ * t / s) ^ 2 := by
    have hid : (3/2 - κ + κ * t / s)^2 - 9 * r * ((t - A)^2 + 3/4 * Q) =
        (4 * ((3/2) * (1+4*c) * s - 3*(1+c)*s + 3*(1+c)*t) ^ 2
          - 9 * (1+4*c) * (4*(1+c)*s^2*(t - A)^2 + 3*c*s^2 - 3*(1+c)*s^2*y^2))
          / (4 * s^2 * (1+4*c)^2) := by
      rw [hκ, hr, hQ]; field_simp; ring
    have : 0 ≤ (3/2 - κ + κ * t / s)^2 - 9 * r * ((t - A)^2 + 3/4 * Q) := by
      rw [hid, hpoly]; apply div_nonneg _ (by positivity)
      have := mul_nonneg hX0 hY0
      have h36 : (0:ℝ) ≤ 36*(1+c) := by linarith only [hc]
      have := mul_nonneg h36 this
      linarith only [this]
    linarith only [this]
  have hHlow : 3 * Real.sqrt r * Real.sqrt ((t - A)^2 + 3/4 * Q) ≤ 3/2 - κ + κ * t / s := by
    have hr0 : 0 ≤ r := by rw [hr]; positivity
    have : 3 * Real.sqrt r * Real.sqrt ((t - A)^2 + 3/4 * Q)
        = Real.sqrt (9 * r * ((t - A)^2 + 3/4 * Q)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this, Real.sqrt_le_iff]; exact ⟨hH0, hHW⟩
  -- Cauchy–Schwarz
  have hCS : lam * (t - A) + (u/2 * Real.sqrt Q) * Real.sqrt P
      ≤ Real.sqrt ((t - A)^2 + 3/4 * Q) * Real.sqrt (5+3*c) := by
    have h := cs (t - A) (u/2 * Real.sqrt Q) lam (Real.sqrt P)
    have e1 : (t - A)^2 + (u/2 * Real.sqrt Q)^2 = (t - A)^2 + 3/4 * Q := by
      rw [mul_pow, div_pow, hu, Real.sq_sqrt hQ0]; ring
    have e2 : lam^2 + (Real.sqrt P)^2 = 5+3*c := by rw [Real.sq_sqrt hP0, hP]; ring
    rw [e1, e2] at h
    rw [mul_comm lam]; exact h
  -- t - A ≥ 3/(8(1+c))
  have htA : 3 ≤ 8*(1+c) * (t - A) := by
    have h1 : 3 ≤ 4*(1+c)*(t^2 - A^2) := by
      have : t^2 - A^2 = 3/4*(1-y^2) := by rw [ht2]; linarith only [hsum]
      rw [this]; linarith only [hy2']
    have hA1 : A ≤ 1 := by nlinarith only [sq_nonneg b, sq_nonneg (A - 1), hsum, hyL, hc]
    have ht1 : t ≤ 1 := by nlinarith only [sq_nonneg b, ht2, ht0]
    have htApos : 0 < t + A := by
      by_contra hcon; push Not at hcon
      have h3 : t^2 ≤ A^2 := by nlinarith only [hcon, ht0]
      nlinarith only [h3, h1, hc1]
    have hpos : 0 < t^2 - A^2 := by
      have : 0 < 4*(1+c)*(t^2-A^2) := by linarith only [h1]
      exact (pos_iff_pos_of_mul_pos this).1 (by linarith only [hc])
    have h5 : t - A ≥ 0 := by nlinarith only [htApos, hpos]
    have hle2 : t + A ≤ 2 := by linarith only [hA1, ht1]
    have h8 : (t-A)*(t+A) ≤ (t-A)*2 := mul_le_mul_of_nonneg_left hle2 h5
    have h9 := mul_le_mul_of_nonneg_left h8 (by linarith only [hc] : (0:ℝ) ≤ 4*(1+c))
    have e : 4*(1+c)*(t^2 - A^2) = 4*(1+c)*((t-A)*(t+A)) := by ring
    linarith only [h1, h9, e]
  have hcoef := mu_coef_pos c hc hcD
  rw [← hr] at hcoef
  have hWlo : t - A ≤ Real.sqrt ((t - A)^2 + 3/4 * Q) := by
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    linarith only [hQ0]
  have hmu : mu c = 3/(8*(1+c)) * (3 * Real.sqrt r - Real.sqrt (5+3*c)) := by
    unfold mu; rw [hr]
  have htA' : 3/(8*(1+c)) ≤ t - A := by rw [div_le_iff₀ (by positivity)]; linarith only [htA]
  rw [hmu]
  have h1 : 3/(8*(1+c)) * (3 * Real.sqrt r - Real.sqrt (5+3*c))
      ≤ (t - A) * (3 * Real.sqrt r - Real.sqrt (5+3*c)) :=
    mul_le_mul_of_nonneg_right htA' (by linarith only [hcoef])
  have h2 : (t - A) * (3 * Real.sqrt r - Real.sqrt (5+3*c))
      ≤ Real.sqrt ((t - A)^2 + 3/4 * Q) * (3 * Real.sqrt r - Real.sqrt (5+3*c)) :=
    mul_le_mul_of_nonneg_right hWlo (by linarith only [hcoef])
  have h3 : Real.sqrt ((t - A)^2 + 3/4 * Q) * (3 * Real.sqrt r - Real.sqrt (5+3*c))
      = 3 * Real.sqrt r * Real.sqrt ((t - A)^2 + 3/4 * Q) - Real.sqrt ((t - A)^2 + 3/4 * Q) * Real.sqrt (5+3*c) := by ring
  have h4 : u/2 * (Real.sqrt P * Real.sqrt Q) = (u/2 * Real.sqrt Q) * Real.sqrt P := by ring
  linarith only [h1, h2, h3, h4, hHlow, hCS]

end RGCLemma31

open RGCLemma31 RecGaussColoring.Main in
theorem solution (c : ℝ) (hc : 0 < c) (hcD : c < cDagger)
    (a lam y τ : ℝ) (hK : (a,lam) ∈ parameterRegion c)
    (hy : y ∈ Set.Icc (-typeBound c) (typeBound c)) (hτ : τ ≤ mu c/2) :
  |transB a y| ≤ corrBound c ∧
    mu c-τ ≤ potential c (transB a y) (nextLambda c a lam y τ) - potential c a lam := by
  obtain ⟨⟨ha1, ha2⟩, ⟨hl0, hl1⟩⟩ := Set.mem_prod.1 hK
  obtain ⟨hy1, hy2⟩ := hy
  simp only at ha1 ha2 hl0 hl1
  have hc1 : 0 < 1 + c := by linarith
  have hu : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hL0 : 0 ≤ corrBound c := by unfold corrBound; positivity
  have hL2 : corrBound c ^ 2 = (1+4*c)/(4*(1+c)) := by
    unfold corrBound
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
  have ha2' : a ^ 2 ≤ (1+4*c)/(4*(1+c)) := hL2 ▸ sq_le_sq' ha1 ha2
  have hy2' : y ^ 2 * (1+c) ≤ c := by
    have h := sq_le_sq' hy1 hy2
    rw [typeBound, Real.sq_sqrt (by positivity)] at h
    rwa [le_div_iff₀ hc1] at h
  have ha4 : 4*(1+c)*a ^ 2 ≤ 1 + 4*c := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 4*(1+c))).1 ha2'; linarith only [this]
  have hs2 : Real.sqrt (1 - a^2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 < Real.sqrt (1 - a^2) := Real.sqrt_pos.2 (by nlinarith)
  have hs1 : Real.sqrt (1 - a^2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
  have hsum := sumsq a (Real.sqrt (1 - a^2)) y (Real.sqrt 3) hs2 hu
  have hb2 : 4*(1+c)*(transB a y) ^ 2 ≤ 1 + 4*c := by
    have : transB a y = -a/2 + Real.sqrt 3/2*Real.sqrt (1-a^2)*y := rfl
    rw [this]; nlinarith [sq_nonneg (Real.sqrt (1 - a ^ 2) / 2 + Real.sqrt 3 / 2 * a * y)]
  refine ⟨?_, ?_⟩
  · apply abs_le_of_sq_le_sq' _ hL0 |> fun h => abs_le.2 h
    rw [hL2, le_div_iff₀ (by positivity)]; linarith
  have ht2 : Real.sqrt (1 - (transB a y)^2) ^ 2 = 1 - (transB a y) ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have ht0 : 0 < Real.sqrt (1 - (transB a y)^2) := Real.sqrt_pos.2 (by nlinarith)
  have ht1 : Real.sqrt (1 - (transB a y)^2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
  have hP0 : 0 ≤ 5+3*c-lam^2 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 5+3*c by linarith)
    nlinarith
  have hcore := second c a lam y (Real.sqrt 3) (Real.sqrt (1 - a^2)) (transB a y) (transA a y)
    (Real.sqrt (1 - (transB a y)^2)) (5+3*c-lam^2) (c/(1+c)-y^2) (3*(1+c)/(1+4*c))
    ((1+c)/(1+4*c)) hc hcD hu hs2 hs0 hs1 rfl (by unfold transA; ring) ht2 ht0 ha2' hy2' hl0 rfl hP0
    rfl rfl rfl
  have hgoal : potential c (transB a y) (nextLambda c a lam y τ) - potential c a lam
      = (3/2 - 3*(1+c)/(1+4*c) + 3*(1+c)/(1+4*c) * Real.sqrt (1 - (transB a y)^2) / Real.sqrt (1 - a^2)
          - lam * (Real.sqrt (1 - (transB a y)^2) - transA a y)
          - Real.sqrt 3/2 * (Real.sqrt (5+3*c-lam^2) * Real.sqrt (c/(1+c)-y^2)))
        / Real.sqrt (1 - (transB a y)^2) - τ := by
    unfold potential nextLambda
    rw [Real.sqrt_mul hP0]
    field_simp
    ring
  rw [hgoal]
  have hmu0 : 0 < mu c := by
    unfold mu; apply mul_pos (by positivity); linarith [mu_coef_pos c hc hcD]
  have := le_div_self (le_trans hmu0.le hcore) ht0 ht1
  linarith
