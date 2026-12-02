-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.appendix_F_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:18:30.161653+00:00
-- url     : https://prove2.me/submissions/64decb17-0b01-4fbe-9927-8831805bc3f1

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open Set Filter Topology MeasureTheory
open SmoothAmbEq.Gaussian

namespace PsiU

/-- the natural domain of `ψ`: `1 - x > 0` and `1 - αx > 0`. -/
def U (M : Model) : Set ℝ := {x | 0 < 1 - x ∧ 0 < 1 - M.α * x}

lemma U_open (M : Model) : IsOpen (U M) := by
  apply IsOpen.inter
  · exact isOpen_lt continuous_const (continuous_const.sub continuous_id)
  · exact isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))

lemma U_convex (M : Model) : Convex ℝ (U M) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · have : 1 - (a • x + b • y) = a * (1 - x) + b * (1 - y) := by
      simp only [smul_eq_mul]; linear_combination -hab
    rw [this]
    rcases ha.lt_or_eq with ha' | ha'
    · have := hx.1; have := hy.1; positivity
    · subst ha'; simp at hab; subst hab; simpa using hy.1
  · have : 1 - M.α * (a • x + b • y) = a * (1 - M.α * x) + b * (1 - M.α * y) := by
      simp only [smul_eq_mul]; linear_combination -hab
    rw [this]
    rcases ha.lt_or_eq with ha' | ha'
    · have := hx.2; have := hy.2; positivity
    · subst ha'; simp at hab; subst hab; simpa using hy.2

lemma zero_mem (M : Model) : (0 : ℝ) ∈ U M := ⟨by norm_num, by simp⟩

lemma psi_pos (M : Model) {x : ℝ} (hx : x ∈ U M) : 0 < ψ M x := by
  simp only [ψ]
  have := Real.rpow_pos_of_pos hx.1 ((M.α - 2) / (M.α - 1))
  have := Real.rpow_pos_of_pos hx.2 (M.α / (M.α - 1))
  positivity

lemma psi_cont (M : Model) : ContinuousOn (ψ M) (U M) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  show ContinuousAt (fun x => Real.exp (x / (1 - x)) * (1 - x) ^ ((M.α - 2) / (M.α - 1))
    * (1 - M.α * x) ^ (M.α / (M.α - 1))) x
  apply ContinuousAt.mul
  apply ContinuousAt.mul
  · exact Real.continuous_exp.continuousAt.comp
      (continuousAt_id.div (continuousAt_const.sub continuousAt_id) hx.1.ne')
  · exact (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl hx.1.ne')
  · exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow_const
      (Or.inl hx.2.ne')

lemma inv_psi_cont (M : Model) : ContinuousOn (fun s => 1 / ψ M s) (U M) :=
  continuousOn_const.div (psi_cont M) (fun x hx => (psi_pos M hx).ne')

lemma Psi_deriv (M : Model) {x : ℝ} (hx : x ∈ U M) : HasDerivAt (Ψ M) (1 / ψ M x) x := by
  have hsub : uIcc 0 x ⊆ U M := (U_convex M).segment_subset (zero_mem M) hx |>.trans' (by
    rw [segment_eq_uIcc])
  have hint : IntervalIntegrable (fun s => 1 / ψ M s) volume 0 x :=
    ((inv_psi_cont M).mono hsub).intervalIntegrable
  have h := intervalIntegral.integral_hasDerivAt_right hint
    ((inv_psi_cont M).stronglyMeasurableAtFilter (U_open M) x hx)
    ((inv_psi_cont M).continuousAt ((U_open M).mem_nhds hx))
  exact h

lemma Psi_zero (M : Model) : Ψ M 0 = 0 := by simp [Ψ]

theorem psi_uniq (M : Model) (n : ℝ → ℝ)
    (hn : ∀ t ∈ Icc 0 M.T, HasDerivWithinAt n (M.ζ M.T / M.σ ^ 2 * ψ M (n t)) (Icc 0 M.T) t)
    (h0 : n 0 = 0) (hU : ∀ t ∈ Icc 0 M.T, 0 < 1 - n t ∧ 0 < 1 - M.α * n t) :
    ∀ t ∈ Icc 0 M.T, Ψ M (n t) = M.ζ M.T / M.σ ^ 2 * t := by
  set c := M.ζ M.T / M.σ ^ 2 with hc
  set Φ := fun t => Ψ M (n t) - c * t with hΦ
  have hΦd : ∀ t ∈ Icc 0 M.T, HasDerivWithinAt Φ 0 (Icc 0 M.T) t := by
    intro t ht
    have hp := psi_pos M (hU t ht)
    have h1 := (Psi_deriv M (hU t ht)).comp_hasDerivWithinAt t (hn t ht)
    have h2 := ((hasDerivAt_id t).const_mul c).hasDerivWithinAt (s := Icc 0 M.T)
    refine (h1.sub h2).congr_deriv ?_
    field_simp
    ring
  have hdiff : DifferentiableOn ℝ Φ (Icc 0 M.T) := fun s hs => (hΦd s hs).differentiableWithinAt
  have hconst := constant_of_derivWithin_zero hdiff
    (fun s hs => (hΦd s (Ico_subset_Icc_self hs)).derivWithin
      (uniqueDiffOn_Icc M.hT s (Ico_subset_Icc_self hs)))
  intro t ht
  have e := hconst t ht
  simp only [hΦ, h0, Psi_zero, mul_zero, sub_zero] at e
  linarith

theorem uniq (M : Model) (n₁ n₂ : ℝ → ℝ)
    (hn₁ : ∀ t ∈ Icc 0 M.T, HasDerivWithinAt n₁ (M.ζ M.T / M.σ ^ 2 * ψ M (n₁ t)) (Icc 0 M.T) t)
    (hn₂ : ∀ t ∈ Icc 0 M.T, HasDerivWithinAt n₂ (M.ζ M.T / M.σ ^ 2 * ψ M (n₂ t)) (Icc 0 M.T) t)
    (h₁0 : n₁ 0 = 0) (h₂0 : n₂ 0 = 0)
    (hU₁ : ∀ t ∈ Icc 0 M.T, 0 < 1 - n₁ t ∧ 0 < 1 - M.α * n₁ t)
    (hU₂ : ∀ t ∈ Icc 0 M.T, 0 < 1 - n₂ t ∧ 0 < 1 - M.α * n₂ t) :
    (∀ t ∈ Icc 0 M.T, Ψ M (n₁ t) = M.ζ M.T / M.σ ^ 2 * t) ∧ ∀ t ∈ Icc 0 M.T, n₁ t = n₂ t := by
  have hA := psi_uniq M n₁ hn₁ h₁0 hU₁
  have hB := psi_uniq M n₂ hn₂ h₂0 hU₂
  refine ⟨hA, fun t ht => ?_⟩
  have hmono : StrictMonoOn (Ψ M) (U M) := by
    apply strictMonoOn_of_deriv_pos (U_convex M)
    · exact fun x hx => (Psi_deriv M hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [(U_open M).interior_eq] at hx
      rw [(Psi_deriv M hx).deriv]
      exact one_div_pos.mpr (psi_pos M hx)
  exact hmono.injOn (hU₁ t ht) (hU₂ t ht) ((hA t ht).trans (hB t ht).symm)

end PsiU

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (n₁ n₂ : ℝ → ℝ)
    (hn₁ : ∀ t ∈ Icc 0 M.T, HasDerivWithinAt n₁ (M.ζ M.T / M.σ ^ 2 * ψ M (n₁ t)) (Icc 0 M.T) t)
    (hn₂ : ∀ t ∈ Icc 0 M.T, HasDerivWithinAt n₂ (M.ζ M.T / M.σ ^ 2 * ψ M (n₂ t)) (Icc 0 M.T) t)
    (h₁0 : n₁ 0 = 0) (h₂0 : n₂ 0 = 0)
    (hU₁ : ∀ t ∈ Icc 0 M.T, 0 < 1 - n₁ t ∧ 0 < 1 - M.α * n₁ t)
    (hU₂ : ∀ t ∈ Icc 0 M.T, 0 < 1 - n₂ t ∧ 0 < 1 - M.α * n₂ t) :
    (∀ t ∈ Icc 0 M.T, Ψ M (n₁ t) = M.ζ M.T / M.σ ^ 2 * t) ∧ ∀ t ∈ Icc 0 M.T, n₁ t = n₂ t :=
  PsiU.uniq M n₁ n₂ hn₁ hn₂ h₁0 h₂0 hU₁ hU₂
