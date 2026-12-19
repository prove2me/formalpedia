-- Prove2me | solution 1 for PriorAgnosticAgg.Reg01_kong_eq_quarter_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:03:00.904483+00:00
-- url     : https://prove2.me/submissions/d3da5398-3b67-4658-b40d-69aca84ccd1a

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
import Theorems.hex_2c.hex_d7.Thm_PriorAgnosticAgg_RegGen_kong_eq_quarter_iff
import Theorems.hex_95.hex_01.Thm_PriorAgnosticAgg_RegGen_fAlpha_eq_quarter_iff
import Theorems.hex_35.hex_73.Thm_PriorAgnosticAgg_RegGen_fAlpha_gt_quarter

universe u
namespace PriorAgnosticAgg

namespace KongGen

lemma exists_x (α : ℝ) (hα : 1 < α) :
    ∃ x ∈ Set.Ioo (0:ℝ) 1, 1 / 4 < (fAlpha α x x - x) ^ 2 + x * (1 - x) := by
  set δ := 2 * α - 2 with hδ
  have hδ0 : 0 < δ := by linarith
  set ε := δ / (2 * δ + 4) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by rw [hε, div_le_iff₀ (by positivity)]; linarith
  have hε2 : 4 * ε ≤ δ := by
    rw [hε, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  set r := 1 - ε with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hx0 : 0 < 1 / (1 + r) := by positivity
  have hx1 : 1 / (1 + r) < 1 := by rw [div_lt_one (by positivity)]; linarith
  refine ⟨1 / (1 + r), ⟨hx0, hx1⟩, ?_⟩
  have hodds : (1 - 1 / (1 + r)) / (1 / (1 + r)) = r := by field_simp; ring
  have hF : fAlpha α (1 / (1 + r)) (1 / (1 + r)) = 1 / (1 + r ^ 2 * r ^ δ) := by
    unfold fAlpha
    rw [if_neg (by rintro (⟨h, -⟩ | ⟨h, -⟩) <;> linarith), if_neg (by rintro (h | h) <;> linarith),
      if_neg (by rintro (h | h) <;> linarith), hodds, ← Real.rpow_add hr0,
      show α + α = ((2:ℕ):ℝ) + δ by rw [hδ]; push_cast; ring, Real.rpow_add hr0, Real.rpow_natCast]
  have hρ0 : 0 < r ^ δ := Real.rpow_pos_of_pos hr0 _
  have hρ : r ^ δ * (1 + δ * ε) ≤ 1 := by
    rw [Real.rpow_def_of_pos hr0]
    have hl : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log r * δ ≤ -(δ * ε) := by nlinarith
    have h3 : 1 + δ * ε ≤ Real.exp (δ * ε) := by linarith [Real.add_one_le_exp (δ * ε)]
    calc Real.exp (Real.log r * δ) * (1 + δ * ε) ≤ Real.exp (-(δ * ε)) * Real.exp (δ * ε) := by
          gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [hF]
  set ρ := r ^ δ
  have hρ1 : ρ ≤ 1 := by nlinarith [mul_pos hδ0 hε0]
  have key : r ^ 2 * ρ * (3 - r) < 3 * r - 1 := by
    have e1 : r ^ 2 * (3 - r) = 2 - 3 * ε + ε ^ 3 := by rw [hr]; ring
    have e2 : ε ^ 2 < (2 - 3 * ε) * δ := by nlinarith
    have hpos : 0 < r ^ 2 * (3 - r) := mul_pos (by positivity) (by linarith)
    have : r ^ 2 * ρ * (3 - r) * (1 + δ * ε) ≤ r ^ 2 * (3 - r) := by
      have := mul_le_mul_of_nonneg_left hρ hpos.le
      nlinarith
    have h4 : r ^ 2 * (3 - r) < (3 * r - 1) * (1 + δ * ε) := by
      rw [e1, hr]; nlinarith
    have h5 : 0 < 1 + δ * ε := by positivity
    nlinarith
  have hR0 : 0 ≤ r ^ 2 * ρ := by positivity
  have hR1 : r ^ 2 * ρ < 1 := by nlinarith
  set R := r ^ 2 * ρ
  have hA : 2 * (1 + r) - (3 - r) * (1 + R) > 0 := by nlinarith
  have hFx : 1 / (1 + R) - (2 * (1 / (1 + r)) - 1 / 2) > 0 := by
    have : 1 / (1 + R) - (2 * (1 / (1 + r)) - 1 / 2)
        = (2 * (1 + r) - (3 - r) * (1 + R)) / (2 * (1 + R) * (1 + r)) := by field_simp; ring
    rw [this]; positivity
  have hFh : 1 / (1 + R) - 1 / 2 > 0 := by
    have : 1 / (1 + R) - 1 / 2 = (1 - R) / (2 * (1 + R)) := by field_simp; ring
    rw [this]; apply div_pos <;> linarith
  have id : (1 / (1 + R) - 1 / (1 + r)) ^ 2 + 1 / (1 + r) * (1 - 1 / (1 + r)) - 1 / 4
      = (1 / (1 + R) - (2 * (1 / (1 + r)) - 1 / 2)) * (1 / (1 + R) - 1 / 2) := by ring
  nlinarith [mul_pos hFx hFh]

/-- On the diagonal, Kong et al.'s aggregator with exponent `2l - 1` coincides with `f_{(3-2l)/2}`. -/
lemma kong_diag (l x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    (1 - (x + x) / 2) ^ (2 * l - 1) * x * x /
        ((1 - (x + x) / 2) ^ (2 * l - 1) * x * x + ((x + x) / 2) ^ (2 * l - 1) * (1 - x) * (1 - x))
      = fAlpha ((3 - 2 * l) / 2) x x := by
  obtain ⟨h0, h1⟩ := hx
  have hm : (x + x) / 2 = x := by ring
  rw [hm]
  have ho : 0 < (1 - x) / x := div_pos (by linarith) h0
  have h1x : 0 < 1 - x := by linarith
  unfold fAlpha
  rw [if_neg (by rintro (⟨h, -⟩ | ⟨h, -⟩) <;> linarith), if_neg (by rintro (h | h) <;> linarith),
    if_neg (by rintro (h | h) <;> linarith), ← Real.rpow_add ho,
    show (3 - 2 * l) / 2 + (3 - 2 * l) / 2 = (2:ℝ) - (2 * l - 1) by ring, Real.rpow_sub ho,
    Real.div_rpow h1x.le h0.le, Real.div_rpow h1x.le h0.le]
  have a : 0 < (1 - x) ^ (2 * l - 1) := Real.rpow_pos_of_pos h1x _
  have b : 0 < x ^ (2 * l - 1) := Real.rpow_pos_of_pos h0 _
  have c : ((1 - x) ^ (2:ℝ)) = (1 - x) ^ 2 := by norm_cast
  have d : (x ^ (2:ℝ)) = x ^ 2 := by norm_cast
  rw [c, d]
  field_simp

end KongGen

lemma reg01_le_gen' (f : ℝ → ℝ → ℝ) :
    Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ RegGen.{u} f := by
  unfold RegGen Reg
  exact iSup_mono fun I => iSup_le fun _ => le_iSup (fun _ : True => ((regret f I : ℝ) : EReal)) trivial

lemma reg01_ge_quarter (f : ℝ → ℝ → ℝ) :
    ((1 / 4 : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  refine le_trans ?_ (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).1
  rw [EReal.coe_le_coe_iff]
  nlinarith [sq_nonneg (f (1 / 2) (1 / 2) - 1 / 2)]

/-- **Log-odds family with known states `{0,1}`: minimax iff `α ≤ 1`.** -/
theorem Reg01_fAlpha_eq_quarter_iff_aux (α : ℝ) (hα : 0 ≤ α) :
    Reg.{u} (fAlpha α) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 1 := by
  constructor
  · intro h
    by_contra hc
    have := (RegGen_fAlpha_gt_quarter.{u} α (lt_of_not_ge hc)).1
    rw [h] at this
    exact lt_irrefl _ this
  · intro h
    refine le_antisymm ?_ (reg01_ge_quarter.{u} _)
    exact (reg01_le_gen'.{u} _).trans ((RegGen_fAlpha_eq_quarter_iff.{u} α hα).2 h).le

/-- **Kong et al. family with known states `{0,1}`: minimax iff `λ̂ ≥ 1/2`.** -/
theorem Reg01_kong_eq_quarter_iff_aux (l : ℝ) (hl : l ≤ 1) :
    Reg.{u} (fun x₁ x₂ : ℝ => if x₁ = 1 ∧ x₂ = 1 then 1 else
      (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ + ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)
      = ((1 / 4 : ℝ) : EReal) ↔ 1 / 2 ≤ l := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨x, hx, hlt⟩ := KongGen.exists_x ((3 - 2 * l) / 2) (by linarith)
    rw [← KongGen.kong_diag l x hx] at hlt
    obtain ⟨h2, -⟩ := RegGen_ge_diag.{u} (fun x₁ x₂ : ℝ => if x₁ = 1 ∧ x₂ = 1 then 1 else
      (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ + ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) x hx
    have hx1 : ¬ (x = 1 ∧ x = 1) := fun h' => by linarith [hx.2, h'.1]
    simp only [if_neg hx1] at h2
    rw [h] at h2
    exact absurd (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hlt) h2) (lt_irrefl _)
  · intro h
    refine le_antisymm ?_ (reg01_ge_quarter.{u} _)
    exact (reg01_le_gen'.{u} _).trans ((RegGen_kong_eq_quarter_iff.{u} l hl).2 h).le

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (l : ℝ) (hl : l ≤ 1) :
    Reg.{u} (fun x₁ x₂ : ℝ => if x₁ = 1 ∧ x₂ = 1 then 1 else
      (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ + ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)
      = ((1 / 4 : ℝ) : EReal) ↔ 1 / 2 ≤ l :=
  Reg01_kong_eq_quarter_iff_aux.{u} l hl
