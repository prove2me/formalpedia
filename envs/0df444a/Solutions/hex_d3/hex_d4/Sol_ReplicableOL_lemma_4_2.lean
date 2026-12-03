-- Prove2me | solution 1 for ReplicableOL.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:01:24.037152+00:00
-- url     : https://prove2.me/submissions/0d579e87-850c-4c98-8a8d-aefcee6826f8

import Definitions.hex_37.hex_34.Def_ReplicableOL_selfHazard

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory ProbabilityTheory ReplicableOL
open scoped BigOperators

private def mismatch {B : Type*} [DecidableEq B] (a b : B) : ℝ :=
  if a ≠ b then 1 else 0

private lemma mismatch_symm {B : Type*} [DecidableEq B] (a b : B) :
    mismatch a b = mismatch b a := by
  simp only [mismatch, ne_comm]

private lemma mismatch_triangle {B : Type*} [DecidableEq B] (a b c : B) :
    mismatch a c ≤ mismatch a b + mismatch b c := by
  by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c <;>
    simp_all [mismatch]

private def disagreement {A B : Type*} [Fintype A] [DecidableEq B]
    (w : A → ℝ) (f g : A → B) : ℝ :=
  ∑ a, ∑ b, w a * w b * mismatch (f a) (g b)

private lemma disagreement_symm {A B : Type*} [Fintype A] [DecidableEq B]
    (w : A → ℝ) (f g : A → B) :
    disagreement w f g = disagreement w g f := by
  unfold disagreement
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [mismatch_symm]
  ring

private lemma self_disagreement_bound {A B : Type*} [Fintype A] [DecidableEq B]
    (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hws : ∑ a, w a = 1)
    (f g : A → B) : disagreement w f f ≤ 2 * disagreement w f g := by
  classical
  have hleft :
      (∑ a, ∑ b, ∑ c, w a * w b * w c * mismatch (f a) (f b)) =
        disagreement w f f := by
    unfold disagreement
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    calc
      (∑ c, w a * w b * w c * mismatch (f a) (f b)) =
          (w a * w b * mismatch (f a) (f b)) * (∑ c, w c) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro c hc
            ring
      _ = w a * w b * mismatch (f a) (f b) := by rw [hws, mul_one]
  have hfirst :
      (∑ a, ∑ b, ∑ c, w a * w b * w c * mismatch (f a) (g c)) =
        disagreement w f g := by
    unfold disagreement
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c hc
    calc
      (∑ b, w a * w b * w c * mismatch (f a) (g c)) =
          (w a * w c * mismatch (f a) (g c)) * (∑ b, w b) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b hb
            ring
      _ = w a * w c * mismatch (f a) (g c) := by rw [hws, mul_one]
  have hsecond :
      (∑ a, ∑ b, ∑ c, w a * w b * w c * mismatch (g c) (f b)) =
        disagreement w f g := by
    unfold disagreement
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c hc
    rw [mismatch_symm (g c) (f b)]
    calc
      (∑ a, w a * w b * w c * mismatch (f b) (g c)) =
          (w b * w c * mismatch (f b) (g c)) * (∑ a, w a) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a ha
            ring
      _ = w b * w c * mismatch (f b) (g c) := by rw [hws, mul_one]
  have hbound :
      (∑ a, ∑ b, ∑ c, w a * w b * w c * mismatch (f a) (f b)) ≤
        (∑ a, ∑ b, ∑ c, w a * w b * w c * mismatch (f a) (g c)) +
        (∑ a, ∑ b, ∑ c, w a * w b * w c * mismatch (g c) (f b)) := by
    calc
      _ ≤ ∑ a, ∑ b, ∑ c, w a * w b * w c *
          (mismatch (f a) (g c) + mismatch (g c) (f b)) := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro b hb
        apply Finset.sum_le_sum
        intro c hc
        exact mul_le_mul_of_nonneg_left (mismatch_triangle (f a) (g c) (f b))
          (mul_nonneg (mul_nonneg (hw a) (hw b)) (hw c))
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib]
  rw [hleft, hfirst, hsecond] at hbound
  linarith

private lemma block_weight_sum {L : ℕ} (μ : ℝ) :
    (∑ s : Block L, blockWeight μ s) = 1 := by
  classical
  have hbit : (∑ b : Bool, if b then (1 / 2 : ℝ) + μ else 1 / 2 - μ) = 1 := by
    norm_num [Fintype.univ_bool] <;> ring
  calc
    (∑ s : Block L, blockWeight μ s) =
        ∏ _i : Fin L, ∑ b : Bool, if b then (1 / 2 : ℝ) + μ else 1 / 2 - μ :=
      (Fintype.prod_sum (fun (_i : Fin L) (b : Bool) =>
        if b then (1 / 2 : ℝ) + μ else 1 / 2 - μ)).symm
    _ = 1 := by simp only [hbit, Finset.prod_const_one]

private lemma block_weight_nonneg {L : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Icc (-(1 / 4) : ℝ) (1 / 4)) (s : Block L) :
    0 ≤ blockWeight μ s := by
  unfold blockWeight
  apply Finset.prod_nonneg
  intro i hi
  split_ifs <;> linarith [hμ.1, hμ.2]

private lemma hazard_at_bound {k L : ℕ} (Φ : EpochRule k L) (j : Fin k)
    (h h' : Fin j → Block L) (μ : ℝ)
    (hμ : μ ∈ Set.Icc (-(1 / 4) : ℝ) (1 / 4)) :
    hazardAt Φ j h h μ ≤ 2 * hazardAt Φ j h h' μ ∧
    hazardAt Φ j h' h' μ ≤ 2 * hazardAt Φ j h h' μ := by
  classical
  constructor
  · simpa only [hazardAt, disagreement, mismatch] using
      self_disagreement_bound (blockWeight μ) (block_weight_nonneg hμ)
        (block_weight_sum μ) (Φ j h) (Φ j h')
  · have hbound := self_disagreement_bound (blockWeight μ) (block_weight_nonneg hμ)
        (block_weight_sum μ) (Φ j h') (Φ j h)
    rw [disagreement_symm (blockWeight μ) (Φ j h') (Φ j h)] at hbound
    simpa only [hazardAt, disagreement, mismatch] using hbound

private lemma continuous_block_weight {L : ℕ} (s : Block L) :
    Continuous (fun μ : ℝ => blockWeight μ s) := by
  unfold blockWeight
  apply continuous_finset_prod
  intro i hi
  cases h : s i <;> simp only [h, Bool.false_eq_true, if_false, if_true] <;> fun_prop

private lemma continuous_hazard_at {k L : ℕ} (Φ : EpochRule k L) (j : Fin k)
    (h h' : Fin j → Block L) : Continuous (hazardAt Φ j h h') := by
  classical
  unfold hazardAt
  apply continuous_finset_sum
  intro s hs
  apply continuous_finset_sum
  intro s' hs'
  exact ((continuous_block_weight s).mul (continuous_block_weight s')).mul continuous_const

private lemma integrable_hazard_at {k L : ℕ} (Δ : ℝ) (hΔ : 0 < Δ)
    (Φ : EpochRule k L) (j : Fin k) (h h' : Fin j → Block L) :
    Integrable (hazardAt Φ j h h') (uniformPrior Δ) := by
  have hi : Integrable (hazardAt Φ j h h') (volume.restrict (Set.Icc (-Δ) Δ)) :=
    (continuous_hazard_at Φ j h h').integrableOn_Icc
  unfold uniformPrior ProbabilityTheory.cond
  apply hi.smul_measure
  apply ENNReal.inv_ne_top.mpr
  rw [Real.volume_Icc]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))

theorem solution {k L : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1 / 4)
    (Φ : EpochRule k L) (j : Fin k) (h h' : Fin j → Block L) :
    selfHazard Δ Φ j h ≤ 2 * hazard Δ Φ j h h' ∧
    selfHazard Δ Φ j h' ≤ 2 * hazard Δ Φ j h h' ∧
    ∀ μ ∈ Set.Icc (-(1 / 4) : ℝ) (1 / 4),
      hazardAt Φ j h h μ ≤ 2 * hazardAt Φ j h h' μ ∧
      hazardAt Φ j h' h' μ ≤ 2 * hazardAt Φ j h h' μ := by
  classical
  have hae : ∀ᵐ μ ∂(uniformPrior Δ), μ ∈ Set.Icc (-(1 / 4) : ℝ) (1 / 4) := by
    apply ProbabilityTheory.ae_cond_of_forall_mem measurableSet_Icc
    intro μ hμ
    exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  have hfirst : selfHazard Δ Φ j h ≤ 2 * hazard Δ Φ j h h' := by
    unfold selfHazard hazard
    rw [← integral_const_mul]
    apply integral_mono_ae (integrable_hazard_at Δ hΔ Φ j h h)
      ((integrable_hazard_at Δ hΔ Φ j h h').const_mul 2)
    exact hae.mono fun μ hμ => (hazard_at_bound Φ j h h' μ hμ).1
  have hsecond : selfHazard Δ Φ j h' ≤ 2 * hazard Δ Φ j h h' := by
    unfold selfHazard hazard
    rw [← integral_const_mul]
    apply integral_mono_ae (integrable_hazard_at Δ hΔ Φ j h' h')
      ((integrable_hazard_at Δ hΔ Φ j h h').const_mul 2)
    exact hae.mono fun μ hμ => (hazard_at_bound Φ j h h' μ hμ).2
  exact ⟨hfirst, hsecond, fun μ hμ => hazard_at_bound Φ j h h' μ hμ⟩
