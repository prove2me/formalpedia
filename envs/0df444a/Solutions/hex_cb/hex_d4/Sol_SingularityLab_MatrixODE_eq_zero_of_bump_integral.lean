-- Prove2me | solution 1 for SingularityLab.MatrixODE.eq_zero_of_bump_integral
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:22:31.295026+00:00
-- url     : https://prove2.me/submissions/d48ca734-c3ed-4a6b-bab2-2f76abe51026

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}





private theorem contDiff_plateau : ContDiff ℝ 1 plateau := by
  unfold plateau
  have h := Real.smoothTransition.contDiff (n := 1)
  exact (h.comp (contDiff_id.add contDiff_const)).mul (h.comp (contDiff_const.sub contDiff_id))

private theorem differentiable_plateau : Differentiable ℝ plateau :=
  contDiff_plateau.differentiable one_ne_zero



private theorem plateau_nonneg (u : ℝ) : 0 ≤ plateau u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)



private theorem plateau_eq_one {u : ℝ} (hu : |u| ≤ 1) : plateau u = 1 := by
  rw [abs_le] at hu
  unfold plateau
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le
    (by linarith), one_mul]

private theorem plateau_eq_zero {u : ℝ} (hu : 2 ≤ |u|) : plateau u = 0 := by
  unfold plateau
  rcases le_abs'.1 hu with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (show 2 - u ≤ 0 by linarith), mul_zero]











@[fun_prop]
private theorem continuous_bumpAt (t₀ r : ℝ) : Continuous (bumpAt t₀ r) :=
  differentiable_plateau.continuous.comp ((continuous_id.sub continuous_const).div_const r)



private theorem bumpAt_eq_zero {t₀ r t : ℝ} (hr : 0 < r) (ht : 2 * r ≤ |t - t₀|) : bumpAt t₀ r t = 0 :=
  plateau_eq_zero (by rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]; linarith)



private theorem bumpAt_eq_one {t₀ r t : ℝ} (hr : 0 < r) (ht : |t - t₀| ≤ r) : bumpAt t₀ r t = 1 :=
  plateau_eq_one (by rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith)

















/-- Narrow plateau test: a continuous `g` with `∫ bumpAt t₀ δ · g = 0` for all small `δ` vanishes
at `t₀`. -/
private theorem __p2m_sourceProof_ac67cbd141d1498d {g : ℝ → ℝ} (hg : Continuous g) {t₀ : ℝ}
    (h : ∀ δ, 0 < δ → δ ≤ 1 / 2 → ∫ t in (t₀ - 1)..(t₀ + 1), bumpAt t₀ δ t * g t = 0) :
    g t₀ = 0 := by
  -- the positive case, applied to `g` and `-g`
  have key : ∀ g : ℝ → ℝ, Continuous g →
      (∀ δ, 0 < δ → δ ≤ 1 / 2 → ∫ t in (t₀ - 1)..(t₀ + 1), bumpAt t₀ δ t * g t = 0) →
      ¬ 0 < g t₀ := by
    intro g hg h hpos
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hg.continuousAt (g t₀ / 2) (by linarith)
    set δ : ℝ := min (ε / 4) (1 / 4)
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ2 : δ ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
    have hpos_near : ∀ t, |t - t₀| < 2 * δ → 0 < g t := by
      intro t ht
      have hd : dist t t₀ < ε := by
        rw [Real.dist_eq]; exact ht.trans_le (by linarith [min_le_left (ε / 4) (1 / 4)])
      have := hball hd
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.1]
    have hnn : ∀ t, 0 ≤ bumpAt t₀ δ t * g t := by
      intro t
      by_cases ht : |t - t₀| < 2 * δ
      · exact mul_nonneg (plateau_nonneg _) (hpos_near t ht).le
      · rw [bumpAt_eq_zero hδ (not_lt.1 ht), zero_mul]
    have hcont : Continuous fun t => bumpAt t₀ δ t * g t := (continuous_bumpAt t₀ δ).mul hg
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => bumpAt t₀ δ t * g t) volume a b :=
      fun a b => hcont.intervalIntegrable a b
    have hmid : 0 < ∫ t in (t₀ - δ)..(t₀ + δ), bumpAt t₀ δ t * g t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi _ _) (fun t ht => ?_)
        (by linarith)
      have habs : |t - t₀| ≤ δ := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      rw [bumpAt_eq_one hδ habs, one_mul]
      exact hpos_near t (by linarith)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi (t₀ - 1) (t₀ - δ))
      (hi (t₀ - δ) (t₀ + 1))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hi (t₀ - δ) (t₀ + δ))
      (hi (t₀ + δ) (t₀ + 1))
    have h1 : 0 ≤ ∫ t in (t₀ - 1)..(t₀ - δ), bumpAt t₀ δ t * g t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => hnn t
    have h3 : 0 ≤ ∫ t in (t₀ + δ)..(t₀ + 1), bumpAt t₀ δ t * g t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => hnn t
    have := h δ hδ hδ2
    linarith
  rcases lt_trichotomy (g t₀) 0 with hlt | heq | hgt
  · exfalso
    refine key (fun t => -g t) hg.neg (fun δ hδ hδ2 => ?_) (by linarith)
    have := h δ hδ hδ2
    simp only [mul_neg, intervalIntegral.integral_neg, this, neg_zero]
  · exact heq
  · exact absurd hgt (key g hg h)




end SingularityLab.MatrixODE

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.MatrixODE.__p2m_sourceProof_ac67cbd141d1498d) := @SingularityLab.MatrixODE.__p2m_sourceProof_ac67cbd141d1498d
