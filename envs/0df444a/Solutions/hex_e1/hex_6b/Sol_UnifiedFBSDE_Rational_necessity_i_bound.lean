-- Prove2me | solution 1 for UnifiedFBSDE.Rational.necessity_i_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:45:46.976136+00:00
-- url     : https://prove2.me/submissions/4035faac-1986-465a-ba1e-93125a5da061

import Mathlib
import Definitions.hex_89.hex_98.Def_UnifiedFBSDE_Rational_Setting

namespace UnifiedFBSDE.Rational

/-- Explicit constants for the decomposition (5.8). -/
theorem decomp58_explicit (c : Coeffs) (hσ : c.σ₃ ≠ 0) :
    c.IsDecomp58 ((c.b₃ + c.f₃ * c.σ₃) * (c.σ₁ * c.σ₃ + c.σ₂) / c.σ₃ ^ 4)
      (-(c.b₃ * c.σ₁ * c.σ₃ + c.b₃ * c.σ₂ - c.f₁ * c.σ₃ ^ 3 + c.f₃ * c.σ₁ * c.σ₃ ^ 2
          + c.f₃ * c.σ₂ * c.σ₃) / c.σ₃ ^ 3)
      (-(-c.b₁ * c.σ₃ ^ 2 + c.b₃ * c.σ₁ * c.σ₃ + c.b₃ * c.σ₂ - c.f₂ * c.σ₃ ^ 2
          + c.f₃ * c.σ₂ * c.σ₃) / c.σ₃ ^ 2) := by
  intro y hy
  rw [show 1 / c.σ₃ - y = (1 - c.σ₃ * y) / c.σ₃ by field_simp]
  unfold Coeffs.F
  generalize hD : 1 - c.σ₃ * y = D at hy ⊢
  obtain rfl : y = (1 - D) / c.σ₃ := by rw [← hD]; field_simp; ring
  field_simp
  ring

/-- For `y` on the same side of the pole as `h`, `1 − σ₃ y ≠ 0`. -/
theorem one_sub_ne_zero_of_lt (c : Coeffs) (hσ : c.σ₃ ≠ 0) {y : ℝ} (hy : y < 1 / c.σ₃) :
    1 - c.σ₃ * y ≠ 0 := by
  have h3 : 1 - c.σ₃ * y = c.σ₃ * (1 / c.σ₃ - y) := by field_simp
  rw [h3]
  exact mul_ne_zero hσ (by linarith)

/-- `F` is continuous on any set strictly below the pole `1/σ₃`. -/
theorem continuousOn_F_of_lt (c : Coeffs) (hσ : c.σ₃ ≠ 0) {s : Set ℝ}
    (hs : ∀ y ∈ s, y < 1 / c.σ₃) : ContinuousOn c.F s := by
  unfold Coeffs.F
  apply ContinuousOn.add (by fun_prop)
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro y hy
  exact one_sub_ne_zero_of_lt c hσ (hs y hy)

end UnifiedFBSDE.Rational

open UnifiedFBSDE.Rational in
theorem solution (c : Coeffs) (h : ℝ) (hσ : c.σ₃ ≠ 0) (hh : h < 1 / c.σ₃)
    (hFh : c.F h ≤ 0) (hα : c.α₃ < 0) (hnz : ∀ y : ℝ, y ≤ h → c.F y ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℝ, y ≤ h → c.F y ≤ -ε * (h + 1 - y) ^ 2 := by
  have hdec := decomp58_explicit c hσ
  set α₀ := (c.b₃ + c.f₃ * c.σ₃) * (c.σ₁ * c.σ₃ + c.σ₂) / c.σ₃ ^ 4
  set α₁ := -(c.b₃ * c.σ₁ * c.σ₃ + c.b₃ * c.σ₂ - c.f₁ * c.σ₃ ^ 3 + c.f₃ * c.σ₁ * c.σ₃ ^ 2
          + c.f₃ * c.σ₂ * c.σ₃) / c.σ₃ ^ 3
  set α₂ := -(-c.b₁ * c.σ₃ ^ 2 + c.b₃ * c.σ₁ * c.σ₃ + c.b₃ * c.σ₂ - c.f₂ * c.σ₃ ^ 2
          + c.f₃ * c.σ₂ * c.σ₃) / c.σ₃ ^ 2
  set a := 1 / c.σ₃
  set K := α₁ + |α₀| / (a - h)
  have hah : 0 < a - h := by linarith
  -- Upper bound by a quadratic below `h`.
  have hup : ∀ y, y ≤ h → c.F y ≤ c.α₃ * y ^ 2 + α₂ * y + K := by
    intro y hy
    rw [hdec y (one_sub_ne_zero_of_lt c hσ (by linarith))]
    have hay : a - h ≤ a - y := by linarith
    have hb : |α₀ / (a - y)| ≤ |α₀| / (a - h) := by
      rw [abs_div, abs_of_pos (by linarith : 0 < a - y)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hah hay
    have := le_abs_self (α₀ / (a - y))
    simp only [K, Coeffs.α₃] at *
    linarith
  have hcont : ContinuousOn c.F (Set.Iic h) :=
    continuousOn_F_of_lt c hσ (fun y hy => lt_of_le_of_lt hy hh)
  -- `F < 0` on `(−∞, h]`.
  have hneg : ∀ y, y ≤ h → c.F y < 0 := by
    intro y hy
    rcases lt_or_gt_of_ne (hnz y hy) with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨l, hl, hFl⟩ := intermediate_value_Icc' hy (hcont.mono fun z hz => hz.2)
        ⟨hFh, h1.le⟩
      exact hnz l hl.2 hFl
  set R := max (max 1 |h + 1|) (2 * (|α₂| + |K|) / (-c.α₃))
  set y₁ := min h (-R)
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hRh : |h + 1| ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRK : 2 * (|α₂| + |K|) / (-c.α₃) ≤ R := le_max_right _ _
  have hy₁h : y₁ ≤ h := min_le_left _ _
  -- Far part: `F(y) ≤ (α₃/8) (h + 1 − y)²`.
  have hfar : ∀ y, y ≤ y₁ → c.F y ≤ -(-c.α₃ / 8) * (h + 1 - y) ^ 2 := by
    intro y hy
    have hyh : y ≤ h := le_trans hy hy₁h
    set w := -y with hw
    have hwR : R ≤ w := by have := min_le_right h (-R); linarith
    have hw1 : 1 ≤ w := le_trans hR1 hwR
    have hmain : 2 * (|α₂| + |K|) ≤ -c.α₃ * w := by
      have e : 2 * (|α₂| + |K|) / (-c.α₃) * (-c.α₃) = 2 * (|α₂| + |K|) :=
        div_mul_cancel₀ _ (by linarith)
      nlinarith
    have h1 : c.F y ≤ c.α₃ * w ^ 2 + |α₂| * w + |K| := by
      have h0 := hup y hyh
      have e : y = -w := by simp [w]
      have h2 : -α₂ * w ≤ |α₂| * w := mul_le_mul_of_nonneg_right (neg_le_abs α₂) (by linarith)
      have h3 := le_abs_self K
      rw [e] at h0 ⊢
      nlinarith
    have h2 : c.F y ≤ c.α₃ / 2 * w ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hw1 (abs_nonneg K)]
    have hu0 : 0 ≤ h + 1 - y := by linarith
    have hu : h + 1 - y ≤ 2 * w := by
      have := le_abs_self (h + 1)
      have e : y = -w := by simp [w]
      rw [e]; linarith
    have hu2 : (h + 1 - y) ^ 2 ≤ 4 * w ^ 2 := by nlinarith
    nlinarith
  -- Compact part.
  have hcpt : IsCompact (Set.Icc y₁ h) := isCompact_Icc
  obtain ⟨ys, hys, hmax⟩ := hcpt.exists_isMaxOn (Set.nonempty_Icc.mpr hy₁h)
    (hcont.mono fun z hz => hz.2)
  set M := c.F ys
  have hM : M < 0 := hneg ys hys.2
  set U := h + 1 - y₁
  have hU : 1 ≤ U := by simp only [U]; linarith
  have hnear : ∀ y, y₁ ≤ y → y ≤ h → c.F y ≤ -(-M / U ^ 2) * (h + 1 - y) ^ 2 := by
    intro y hy1 hy2
    have hFy : c.F y ≤ M := hmax ⟨hy1, hy2⟩
    have hu1 : 1 ≤ h + 1 - y := by linarith
    have huU : h + 1 - y ≤ U := by simp only [U]; linarith
    have hq : (h + 1 - y) ^ 2 / U ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ (by linarith) huU 2
    have : -(-M / U ^ 2) * (h + 1 - y) ^ 2 = M * ((h + 1 - y) ^ 2 / U ^ 2) := by ring
    rw [this]
    have hq0 : 0 ≤ (h + 1 - y) ^ 2 / U ^ 2 := by positivity
    nlinarith
  refine ⟨min (-c.α₃ / 8) (-M / U ^ 2), lt_min (by linarith) (by
    apply div_pos (by linarith) (by positivity)), ?_⟩
  intro y hy
  have hsq : 0 ≤ (h + 1 - y) ^ 2 := sq_nonneg _
  rcases le_total y y₁ with h1 | h1
  · have := hfar y h1
    have := min_le_left (-c.α₃ / 8) (-M / U ^ 2)
    nlinarith
  · have := hnear y h1 hy
    have := min_le_right (-c.α₃ / 8) (-M / U ^ 2)
    nlinarith
