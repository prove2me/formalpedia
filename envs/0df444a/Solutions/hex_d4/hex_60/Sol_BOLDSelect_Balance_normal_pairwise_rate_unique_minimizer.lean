-- Prove2me | solution 1 for BOLDSelect.Balance.normal_pairwise_rate_unique_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T16:17:30.853298+00:00
-- url     : https://prove2.me/submissions/763bae4b-6f76-409d-8531-5385d3ee1820

import Theorems.hex_86.hex_e6.Thm_BOLDSelect_Balance_rateI_gaussian

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (xstar w : Fin M) (hw : μ w < μ xstar)
    (γ : Fin M → ℝ) (hγ : ∀ x, 0 < γ x) :
    let U := (γ xstar / (s xstar : ℝ) * μ xstar + γ w / (s w : ℝ) * μ w) /
      (γ xstar / (s xstar : ℝ) + γ w / (s w : ℝ))
    U ∈ Ioo (μ w) (μ xstar) ∧
      ENNReal.ofReal (γ xstar) * rateE Fam xstar U (μ xstar) +
          ENNReal.ofReal (γ w) * rateE Fam w U (μ w) =
        (⨅ v ∈ Icc (μ w) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (γ w) * rateE Fam w v (μ w)) ∧
      ∀ v ∈ Icc (μ w) (μ xstar),
        ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (γ w) * rateE Fam w v (μ w) =
          (⨅ v' ∈ Icc (μ w) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v' (μ xstar) +
            ENNReal.ofReal (γ w) * rateE Fam w v' (μ w)) → v = U := by
  intro U
  have hs0 : ∀ x, (0 : ℝ) < s x := fun x => by
    have := hs x; positivity
  have hrate : ∀ x v θ, rateE Fam x v θ = ENNReal.ofReal ((v - θ) ^ 2 / (2 * (s x : ℝ))) := by
    intro x v θ
    unfold rateE
    rw [rateI_gaussian Fam s hs hFam x v θ]
    exact EReal.real_coe_toENNReal _
  set a := γ xstar / (s xstar : ℝ) with ha
  set b := γ w / (s w : ℝ) with hb
  have ha0 : 0 < a := div_pos (hγ _) (hs0 _)
  have hb0 : 0 < b := div_pos (hγ _) (hs0 _)
  have hU : U = (a * μ xstar + b * μ w) / (a + b) := rfl
  have hUL : U * (a + b) = a * μ xstar + b * μ w := by
    rw [hU]; field_simp
  set F : ℝ → ℝ := fun v => γ xstar * ((v - μ xstar) ^ 2 / (2 * (s xstar : ℝ))) +
    γ w * ((v - μ w) ^ 2 / (2 * (s w : ℝ))) with hF
  have hFnn : ∀ v, 0 ≤ F v := by
    intro v
    have := hγ xstar; have := hγ w; have := hs0 xstar; have := hs0 w
    simp only [hF]; positivity
  have hdiff : ∀ v, F v - F U = (a + b) / 2 * (v - U) ^ 2 := by
    intro v
    simp only [hF, ha, hb] at hUL ⊢
    have := hs0 xstar; have := hs0 w
    linear_combination (v - U) * hUL
  have hval : ∀ v, ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
      ENNReal.ofReal (γ w) * rateE Fam w v (μ w) = ENNReal.ofReal (F v) := by
    intro v
    have := hγ xstar; have := hγ w; have := hs0 xstar; have := hs0 w
    rw [hrate, hrate, ← ENNReal.ofReal_mul (hγ _).le, ← ENNReal.ofReal_mul (hγ _).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hb1 : μ w < U := by
    rw [hU, lt_div_iff₀ (by linarith)]; nlinarith
  have hb2 : U < μ xstar := by
    rw [hU, div_lt_iff₀ (by linarith)]; nlinarith
  have hUmem : U ∈ Icc (μ w) (μ xstar) := ⟨hb1.le, hb2.le⟩
  have hinf : (⨅ v ∈ Icc (μ w) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
      ENNReal.ofReal (γ w) * rateE Fam w v (μ w)) = ENNReal.ofReal (F U) := by
    apply le_antisymm
    · refine le_trans (iInf₂_le U hUmem) ?_
      rw [hval U]
    · refine le_iInf₂ fun v _ => ?_
      rw [hval v]
      apply ENNReal.ofReal_le_ofReal
      have := hdiff v
      nlinarith [sq_nonneg (v - U)]
  refine ⟨⟨hb1, hb2⟩, by rw [hinf, hval U], fun v _ heq => ?_⟩
  rw [hinf, hval v] at heq
  have hEq : F v = F U := (ENNReal.ofReal_eq_ofReal_iff (hFnn v) (hFnn U)).1 heq
  have h0 : (a + b) / 2 * (v - U) ^ 2 = 0 := by rw [← hdiff v, hEq]; ring
  have hab : (a + b) / 2 ≠ 0 := by positivity
  have := (mul_eq_zero.1 h0).resolve_left hab
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith


