-- Prove2me | solution 1 for BOLDSelect.Balance.balance_conditions_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:32:03.384861+00:00
-- url     : https://prove2.me/submissions/a32b6442-af6b-4d47-beed-7a66336d5d37

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory Finset Set
open scoped ENNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (xstar : Fin M) (α : Fin M → ℝ) (hα : ∀ x, 0 ≤ α x) (hα1 : ∑ x, α x = 1)
    (u : Fin M → ℝ) (hu : ∀ x, x ≠ xstar → u x ∈ Icc (μ x) (μ xstar))
    (hmin : ∀ x, x ≠ xstar → ∀ v ∈ Icc (μ x) (μ xstar),
      ENNReal.ofReal (α xstar) * rateE Fam xstar (u x) (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x (u x) (μ x) ≤
      ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x))
    (hpos : ∀ x, x ≠ xstar → 0 < rateE Fam x (u x) (μ x))
    (hfin : ∀ x, x ≠ xstar →
      rateE Fam x (u x) (μ x) ≠ ⊤ ∧ rateE Fam xstar (u x) (μ xstar) ≠ ⊤)
    (h5 : ∑ x ∈ univ.erase xstar,
      rateE Fam xstar (u x) (μ xstar) / rateE Fam x (u x) (μ x) = 1)
    (h6 : ∀ x y, x ≠ xstar → y ≠ xstar →
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x)) =
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α y) * rateE Fam y v (μ y)))
    (β : Fin M → ℝ) (hβ : ∀ x, 0 ≤ β x) (hβ1 : ∑ x, β x = 1) (x : Fin M) (hx : x ≠ xstar) :
    ∃ y, y ≠ xstar ∧
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x)) := by
  set S := univ.erase xstar with hS
  set A : Fin M → ℝ := fun y => (rateE Fam xstar (u y) (μ xstar)).toReal with hA
  set B : Fin M → ℝ := fun y => (rateE Fam y (u y) (μ y)).toReal with hB
  have hA0 : ∀ y, 0 ≤ A y := fun y => ENNReal.toReal_nonneg
  have hB0 : ∀ y ∈ S, 0 < B y := fun y hy => by
    have hy' := ne_of_mem_erase hy
    exact ENNReal.toReal_pos (hpos y hy').ne' (hfin y hy').1
  have hEA : ∀ y ∈ S, rateE Fam xstar (u y) (μ xstar) = ENNReal.ofReal (A y) := fun y hy =>
    (ENNReal.ofReal_toReal (hfin y (ne_of_mem_erase hy)).2).symm
  have hEB : ∀ y ∈ S, rateE Fam y (u y) (μ y) = ENNReal.ofReal (B y) := fun y hy =>
    (ENNReal.ofReal_toReal (hfin y (ne_of_mem_erase hy)).1).symm
  have hval : ∀ (γ : Fin M → ℝ), (∀ z, 0 ≤ γ z) → ∀ y ∈ S,
      ENNReal.ofReal (γ xstar) * rateE Fam xstar (u y) (μ xstar) +
        ENNReal.ofReal (γ y) * rateE Fam y (u y) (μ y) =
      ENNReal.ofReal (γ xstar * A y + γ y * B y) := fun γ hγ y hy => by
    rw [hEA y hy, hEB y hy, ← ENNReal.ofReal_mul (hγ _), ← ENNReal.ofReal_mul (hγ _),
      ← ENNReal.ofReal_add (mul_nonneg (hγ _) (hA0 y))
        (mul_nonneg (hγ _) (hB0 y hy).le)]
  -- the value of `Γ_y(α)`
  have hΓα : ∀ y ∈ S, (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (α xstar) *
      rateE Fam xstar v (μ xstar) + ENNReal.ofReal (α y) * rateE Fam y v (μ y)) =
      ENNReal.ofReal (α xstar * A y + α y * B y) := fun y hy => by
    have hy' := ne_of_mem_erase hy
    rw [← hval α hα y hy]
    exact le_antisymm (iInf₂_le (u y) (hu y hy')) (le_iInf₂ (hmin y hy'))
  have hΓβ : ∀ y ∈ S, (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) *
      rateE Fam xstar v (μ xstar) + ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
      ENNReal.ofReal (β xstar * A y + β y * B y) := fun y hy => by
    have hy' := ne_of_mem_erase hy
    rw [← hval β hβ y hy]
    exact iInf₂_le (u y) (hu y hy')
  have hxS : x ∈ S := mem_erase.2 ⟨hx, mem_univ x⟩
  set t := α xstar * A x + α x * B x with ht
  have htnn : 0 ≤ t := add_nonneg (mul_nonneg (hα _) (hA0 x)) (mul_nonneg (hα _) (hB0 x hxS).le)
  have hteq : ∀ y ∈ S, α xstar * A y + α y * B y = t := fun y hy => by
    have hy' := ne_of_mem_erase hy
    have := h6 y x hy' hx
    rw [hΓα y hy, hΓα x hxS] at this
    exact (ENNReal.ofReal_eq_ofReal_iff
      (add_nonneg (mul_nonneg (hα _) (hA0 y)) (mul_nonneg (hα _) (hB0 y hy).le)) htnn).1 this
  -- the total balance condition in real form
  have h5r : ∑ y ∈ S, A y / B y = 1 := by
    have hne : ∀ y ∈ S, rateE Fam xstar (u y) (μ xstar) / rateE Fam y (u y) (μ y) ≠ ⊤ :=
      fun y hy => ENNReal.div_ne_top (hfin y (ne_of_mem_erase hy)).2 (hpos y (ne_of_mem_erase hy)).ne'
    have := congrArg ENNReal.toReal h5
    rw [ENNReal.toReal_sum hne, ENNReal.toReal_one] at this
    rw [← this]
    refine sum_congr rfl fun y _ => ?_
    rw [ENNReal.toReal_div]
  have hsumβ : ∑ y ∈ S, (β xstar * A y + β y * B y) / B y = 1 := by
    have : ∀ y ∈ S, (β xstar * A y + β y * B y) / B y = β xstar * (A y / B y) + β y :=
      fun y hy => by have := (hB0 y hy).ne'; field_simp
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, h5r, mul_one, ← hβ1,
      ← add_sum_erase univ β (mem_univ xstar)]
  have hsumα : ∑ y ∈ S, t / B y = 1 := by
    have : ∀ y ∈ S, t / B y = α xstar * (A y / B y) + α y :=
      fun y hy => by rw [← hteq y hy]; have := (hB0 y hy).ne'; field_simp
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, h5r, mul_one, ← hα1,
      ← add_sum_erase univ α (mem_univ xstar)]
  by_contra hcon
  push Not at hcon
  have hlt : ∑ y ∈ S, t / B y < ∑ y ∈ S, (β xstar * A y + β y * B y) / B y := by
    apply sum_lt_sum_of_nonempty ⟨x, hxS⟩
    intro y hy
    have hy' := ne_of_mem_erase hy
    have h1 := lt_of_lt_of_le (hcon y hy') (hΓβ y hy)
    rw [hΓα x hxS] at h1
    have h2 := (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
    exact div_lt_div_of_pos_right h2 (hB0 y hy)
  linarith


