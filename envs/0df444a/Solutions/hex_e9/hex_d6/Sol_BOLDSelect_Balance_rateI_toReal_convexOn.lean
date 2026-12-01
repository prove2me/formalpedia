-- Prove2me | solution 1 for BOLDSelect.Balance.rateI_toReal_convexOn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:06:58.632713+00:00
-- url     : https://prove2.me/submissions/5c1f6081-51eb-4421-b645-573afce3f4d9

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory
open scoped ENNReal
open BOLDSelect.Balance

private theorem X_rateI_nonneg {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) : 0 ≤ rateI Fam x u θ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  refine le_trans ?_ (le_iSup _ (0 : ℝ))
  simp

private theorem X_le_rateI {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ γ : ℝ) :
    ((γ * u : ℝ) : EReal) - BellWilliams2001.ThresholdPolicy.logMGF (Fam x θ) id γ ≤ rateI Fam x u θ :=
  le_iSup (fun l : ℝ => ((l * u : ℝ) : EReal) - BellWilliams2001.ThresholdPolicy.logMGF (Fam x θ) id l) γ

private theorem X_logMGF_ne_bot {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (θ γ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) :
    BellWilliams2001.ThresholdPolicy.logMGF (Fam x θ) id γ ≠ ⊥ := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  rw [Ne, ENNReal.log_eq_bot_iff, lintegral_eq_zero_iff (by fun_prop)]
  intro h
  obtain ⟨ω, hω⟩ := h.exists
  simp at hω; exact absurd hω (not_le.2 (Real.exp_pos _))

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (S : Set ℝ) (hS : Convex ℝ S)
    (hfin : ∀ u ∈ S, rateI Fam x u θ ≠ ⊤) :
    ConvexOn ℝ S (fun u => (rateI Fam x u θ).toReal) := by
  refine ⟨hS, fun u1 hu1 u2 hu2 a b ha hb hab => ?_⟩
  have h0 : ∀ u, 0 ≤ rateI Fam x u θ := fun u => X_rateI_nonneg Fam x u θ hP
  have hc : ∀ u ∈ S, rateI Fam x u θ = ((rateI Fam x u θ).toReal : EReal) := fun u hu =>
    (EReal.coe_toReal (hfin u hu) (ne_bot_of_le_ne_bot EReal.zero_ne_bot (h0 u))).symm
  have hmem : a • u1 + b • u2 ∈ S := hS hu1 hu2 ha hb hab
  simp only [smul_eq_mul]
  rw [← EReal.coe_le_coe_iff, ← hc _ (by simpa [smul_eq_mul] using hmem)]
  set R1 := (rateI Fam x u1 θ).toReal
  set R2 := (rateI Fam x u2 θ).toReal
  have hb1 : ∀ l, ((l * u1 : ℝ) : EReal) - BellWilliams2001.ThresholdPolicy.logMGF (Fam x θ) id l
      ≤ (R1 : EReal) := fun l => (X_le_rateI Fam x u1 θ l).trans (hc u1 hu1).le
  have hb2 : ∀ l, ((l * u2 : ℝ) : EReal) - BellWilliams2001.ThresholdPolicy.logMGF (Fam x θ) id l
      ≤ (R2 : EReal) := fun l => (X_le_rateI Fam x u2 θ l).trans (hc u2 hu2).le
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre
  refine iSup_le fun l => ?_
  have e1 := hb1 l
  have e2 := hb2 l
  have hbot := X_logMGF_ne_bot Fam x θ l hP
  generalize BellWilliams2001.ThresholdPolicy.logMGF (Fam x θ) id l = L at e1 e2 hbot ⊢
  by_cases htop : L = ⊤
  · subst htop; simp
  · rw [← EReal.coe_toReal htop hbot] at e1 e2 ⊢
    rw [← EReal.coe_sub] at e1 e2 ⊢
    rw [EReal.coe_le_coe_iff] at e1 e2 ⊢
    have : l * (a * u1 + b * u2) - L.toReal = a * (l * u1 - L.toReal) + b * (l * u2 - L.toReal) := by
      linear_combination L.toReal * hab
    rw [this]
    exact add_le_add (mul_le_mul_of_nonneg_left e1 ha) (mul_le_mul_of_nonneg_left e2 hb)

