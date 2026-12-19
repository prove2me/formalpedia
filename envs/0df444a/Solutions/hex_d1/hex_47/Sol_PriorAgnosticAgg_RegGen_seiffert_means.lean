-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_seiffert_means
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:10:57.240144+00:00
-- url     : https://prove2.me/submissions/92d871c4-f8b1-455b-929b-53a6515de163

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_ad.hex_93.Thm_PriorAgnosticAgg_RegGen_harmonic_quadratic_sandwich

universe u

namespace PriorAgnosticAgg

namespace Seiffert

/-- Generic sandwich: a ratio mean `(a-b)/(2 g((a-b)/(a+b)))` lies between `H` and `M₂`. -/
lemma sand_of_ratio (g : ℝ → ℝ) (hodd : ∀ z, g (-z) = -g z)
    (hpos : ∀ z, 0 < z → z ≤ 1 → 0 < g z)
    (hlo : ∀ z, 0 < z → z ≤ 1 → (1 - z ^ 2) * g z ≤ z)
    (hhi : ∀ z, 0 < z → z ≤ 1 → z ≤ Real.sqrt (1 + z ^ 2) * g z)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    2 * a * b / (a + b) ≤ (a - b) / (2 * g ((a - b) / (a + b))) ∧
      (a - b) / (2 * g ((a - b) / (a + b))) ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  -- main case a > b
  have main : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → b < a →
      2 * a * b / (a + b) ≤ (a - b) / (2 * g ((a - b) / (a + b))) ∧
      (a - b) / (2 * g ((a - b) / (a + b))) ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
    intro a b ha hb hlt
    have hS : 0 < a + b := by linarith
    set z := (a - b) / (a + b) with hz
    have z0 : 0 < z := div_pos (by linarith) hS
    have z1 : z ≤ 1 := by rw [hz, div_le_one hS]; linarith
    have hg := hpos z z0 z1
    have hD : a - b = (a + b) * z := by rw [hz]; field_simp
    have hH : 2 * a * b / (a + b) = (a + b) * (1 - z ^ 2) / 2 := by
      rw [hz]; field_simp; ring
    have hQ : Real.sqrt ((a ^ 2 + b ^ 2) / 2) = (a + b) / 2 * Real.sqrt (1 + z ^ 2) := by
      have : (a ^ 2 + b ^ 2) / 2 = ((a + b) / 2) ^ 2 * (1 + z ^ 2) := by rw [hz]; field_simp; ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hf : (a - b) / (2 * g z) = (a + b) / 2 * (z / g z) := by rw [hD]; field_simp
    rw [hH, hQ, hf]
    constructor
    · rw [show (a + b) * (1 - z ^ 2) / 2 = (a + b) / 2 * (1 - z ^ 2) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ hg]; exact hlo z z0 z1
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ hg]; exact hhi z z0 z1
  rcases lt_or_gt_of_ne hab with h | h
  · have := main b a hb ha h
    have e1 : (a - b) / (2 * g ((a - b) / (a + b))) = (b - a) / (2 * g ((b - a) / (b + a))) := by
      have : (a - b) / (a + b) = -((b - a) / (b + a)) := by
        rw [add_comm a b, ← neg_div]; ring
      rw [this, hodd]; rw [mul_neg, div_neg, ← neg_div]; ring
    rw [e1, add_comm a b, show 2 * a * b = 2 * b * a by ring, add_comm (a ^ 2)]
    exact this
  · exact main a b ha hb h

lemma arcsin_props :
    (∀ z, 0 < z → z ≤ 1 → 0 < Real.arcsin z) ∧
    (∀ z, 0 < z → z ≤ 1 → (1 - z ^ 2) * Real.arcsin z ≤ z) ∧
    (∀ z, 0 < z → z ≤ 1 → z ≤ Real.sqrt (1 + z ^ 2) * Real.arcsin z) := by
  have ge : ∀ z, 0 < z → z ≤ 1 → z ≤ Real.arcsin z := by
    intro z z0 z1
    have h := Real.sin_le (Real.arcsin_nonneg.2 z0.le)
    rwa [Real.sin_arcsin (by linarith) z1] at h
  refine ⟨fun z z0 z1 => Real.arcsin_pos.2 z0, ?_, ?_⟩
  · intro z z0 z1
    rcases eq_or_lt_of_le z1 with h1 | h1
    · subst h1; norm_num
    · have hlt : Real.arcsin z < Real.pi / 2 := by
        rw [Real.arcsin_lt_pi_div_two]; exact h1
      have ht := Real.le_tan (Real.arcsin_nonneg.2 z0.le) hlt
      rw [Real.tan_arcsin] at ht
      have hw : 0 < 1 - z ^ 2 := by nlinarith
      have hs : 1 - z ^ 2 ≤ Real.sqrt (1 - z ^ 2) := by
        have := Real.sqrt_le_sqrt (show (1 - z ^ 2) ^ 2 ≤ 1 - z ^ 2 by nlinarith)
        rwa [Real.sqrt_sq hw.le] at this
      have hsp : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.2 hw
      have : Real.arcsin z * Real.sqrt (1 - z ^ 2) ≤ z := by rwa [le_div_iff₀ hsp] at ht
      nlinarith [Real.arcsin_nonneg.2 z0.le]
  · intro z z0 z1
    have h1 : 1 ≤ Real.sqrt (1 + z ^ 2) := by
      have := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1 + z ^ 2 by nlinarith)
      rwa [Real.sqrt_one] at this
    have := ge z z0 z1
    nlinarith [Real.arcsin_nonneg.2 z0.le]

lemma arctan_props :
    (∀ z, 0 < z → z ≤ 1 → 0 < Real.arctan z) ∧
    (∀ z, 0 < z → z ≤ 1 → (1 - z ^ 2) * Real.arctan z ≤ z) ∧
    (∀ z, 0 < z → z ≤ 1 → z ≤ Real.sqrt (1 + z ^ 2) * Real.arctan z) := by
  refine ⟨fun z z0 _ => Real.arctan_pos.2 z0, ?_, ?_⟩
  · intro z z0 z1
    have h0 : 0 ≤ Real.arctan z := (Real.arctan_pos.2 z0).le
    have ht := Real.le_tan h0 (Real.arctan_lt_pi_div_two z)
    rw [Real.tan_arctan] at ht
    nlinarith
  · intro z z0 z1
    have h0 : 0 ≤ Real.arctan z := (Real.arctan_pos.2 z0).le
    have hs := Real.sin_le h0
    rw [Real.sin_arctan] at hs
    have hsp : 0 < Real.sqrt (1 + z ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [div_le_iff₀ hsp] at hs
    linarith

lemma sinh_le_mul_cosh {y : ℝ} (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.cosh y := by
  let h : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hd : ∀ t, HasDerivAt h (t * Real.sinh t) t := by
    intro t
    have := ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
    have e : 1 * Real.cosh t + t * Real.sinh t - Real.cosh t = t * Real.sinh t := by ring
    rw [e] at this
    exact this
  have hmono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun t _ => (hd t).continuousAt.continuousWithinAt)
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t).deriv]
      exact mul_nonneg (le_of_lt ht) (Real.sinh_nonneg_iff.2 (le_of_lt ht))
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
  simp only [h, zero_mul, Real.sinh_zero, sub_zero] at this
  linarith

lemma arsinh_props :
    (∀ z, 0 < z → z ≤ 1 → 0 < Real.arsinh z) ∧
    (∀ z, 0 < z → z ≤ 1 → (1 - z ^ 2) * Real.arsinh z ≤ z) ∧
    (∀ z, 0 < z → z ≤ 1 → z ≤ Real.sqrt (1 + z ^ 2) * Real.arsinh z) := by
  refine ⟨fun z z0 _ => Real.arsinh_pos_iff.2 z0, ?_, ?_⟩
  · intro z z0 z1
    have h0 : 0 ≤ Real.arsinh z := Real.arsinh_nonneg_iff.2 z0.le
    have hs := Real.self_le_sinh_iff.2 h0
    rw [Real.sinh_arsinh] at hs
    nlinarith
  · intro z z0 z1
    have h0 : 0 ≤ Real.arsinh z := Real.arsinh_nonneg_iff.2 z0.le
    have hs := sinh_le_mul_cosh h0
    rw [Real.sinh_arsinh, Real.cosh_arsinh] at hs
    linarith

lemma ratio_sand (g : ℝ → ℝ) (hodd : ∀ z, g (-z) = -g z)
    (hp : (∀ z, 0 < z → z ≤ 1 → 0 < g z) ∧ (∀ z, 0 < z → z ≤ 1 → (1 - z ^ 2) * g z ≤ z) ∧
      (∀ z, 0 < z → z ≤ 1 → z ≤ Real.sqrt (1 + z ^ 2) * g z)) :
    ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      2 * x₁ * x₂ / (x₁ + x₂) ≤ (if x₁ = x₂ then x₁ else (x₁ - x₂) / (2 * g ((x₁ - x₂) / (x₁ + x₂)))) ∧
      (if x₁ = x₂ then x₁ else (x₁ - x₂) / (2 * g ((x₁ - x₂) / (x₁ + x₂)))) ≤ Real.sqrt ((x₁ ^ 2 + x₂ ^ 2) / 2) := by
  intro x₁ h₁ x₂ h₂
  by_cases he : x₁ = x₂
  · subst he; rw [if_pos rfl]
    constructor
    · rcases eq_or_lt_of_le h₁.1 with h | h
      · subst h; simp
      · rw [div_le_iff₀ (by linarith)]; nlinarith
    · rw [show (x₁ ^ 2 + x₁ ^ 2) / 2 = x₁ ^ 2 by ring, Real.sqrt_sq h₁.1]
  · rw [if_neg he]; exact sand_of_ratio g hodd hp.1 hp.2.1 hp.2.2 h₁.1 h₂.1 he

lemma measurable_ratio (g : ℝ → ℝ) (hg : Continuous g) :
    Measurable (Function.uncurry fun x₁ x₂ : ℝ =>
      if x₁ = x₂ then x₁ else (x₁ - x₂) / (2 * g ((x₁ - x₂) / (x₁ + x₂)))) := by
  have : (Function.uncurry fun x₁ x₂ : ℝ =>
      if x₁ = x₂ then x₁ else (x₁ - x₂) / (2 * g ((x₁ - x₂) / (x₁ + x₂))))
      = fun p : ℝ × ℝ => if p.1 = p.2 then p.1 else (p.1 - p.2) / (2 * g ((p.1 - p.2) / (p.1 + p.2))) := by
    funext p; rfl
  rw [this]
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_fst ?_
  have hgm := hg.measurable
  fun_prop

end Seiffert

/-- **Seiffert's two means and the Neuman–Sándor mean are general-minimax.** -/
theorem RegGen_seiffert_means_aux :
    RegGen.{u} (fun x₁ x₂ => if x₁ = x₂ then x₁ else
        (x₁ - x₂) / (2 * Real.arcsin ((x₁ - x₂) / (x₁ + x₂)))) = ((1 / 4 : ℝ) : EReal) ∧
    RegGen.{u} (fun x₁ x₂ => if x₁ = x₂ then x₁ else
        (x₁ - x₂) / (2 * Real.arctan ((x₁ - x₂) / (x₁ + x₂)))) = ((1 / 4 : ℝ) : EReal) ∧
    RegGen.{u} (fun x₁ x₂ => if x₁ = x₂ then x₁ else
        (x₁ - x₂) / (2 * Real.arsinh ((x₁ - x₂) / (x₁ + x₂)))) = ((1 / 4 : ℝ) : EReal) := by
  refine ⟨?_, ?_, ?_⟩
  · exact RegGen_harmonic_quadratic_sandwich.{u} _
      (Seiffert.measurable_ratio _ Real.continuous_arcsin)
      (Seiffert.ratio_sand _ Real.arcsin_neg Seiffert.arcsin_props)
  · exact RegGen_harmonic_quadratic_sandwich.{u} _
      (Seiffert.measurable_ratio _ Real.continuous_arctan)
      (Seiffert.ratio_sand _ Real.arctan_neg Seiffert.arctan_props)
  · exact RegGen_harmonic_quadratic_sandwich.{u} _
      (Seiffert.measurable_ratio _ Real.continuous_arsinh)
      (Seiffert.ratio_sand _ Real.arsinh_neg Seiffert.arsinh_props)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    RegGen.{u} (fun x₁ x₂ => if x₁ = x₂ then x₁ else
        (x₁ - x₂) / (2 * Real.arcsin ((x₁ - x₂) / (x₁ + x₂)))) = ((1 / 4 : ℝ) : EReal) ∧
    RegGen.{u} (fun x₁ x₂ => if x₁ = x₂ then x₁ else
        (x₁ - x₂) / (2 * Real.arctan ((x₁ - x₂) / (x₁ + x₂)))) = ((1 / 4 : ℝ) : EReal) ∧
    RegGen.{u} (fun x₁ x₂ => if x₁ = x₂ then x₁ else
        (x₁ - x₂) / (2 * Real.arsinh ((x₁ - x₂) / (x₁ + x₂)))) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_seiffert_means_aux.{u}
