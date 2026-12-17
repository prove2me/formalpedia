-- Prove2me | solution 1 for ProcessingNetworks.CTMCFoster.uniformized_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-06T05:15:21.949898+00:00
-- url     : https://prove2.me/submissions/fc9a1afc-54a7-4e34-aa3a-98fd0391cd54

import Mathlib
import Definitions.hex_2f.hex_83.Def_MatrixAnalytic_ProductForm_Chain
import Definitions.hex_d0.hex_f6.Def_KellyStochasticNetworks_MaxWeight_Chain
import Definitions.hex_54.hex_61.Def_ProcessingNetworks_Stability_MarkovRepresentation
import Definitions.hex_e0.hex_6a.Def_ProcessingNetworks_CTMCFoster_jumpPMF
import Definitions.hex_e7.hex_34.Def_ProcessingNetworks_CTMCFoster_uniformizedPMF

open MatrixAnalytic.ProductForm ProcessingNetworks.CTMCFoster

namespace UnifIrrAux

variable {S : Type*} [Countable S] [DecidableEq S] {Λ : S → S → ℝ}

/-- A positive jump-chain transition is a positive transition of the uniformized chain. -/
lemma unif_pos_of_jump_pos (hΛ : IsGeneratorC Λ) {η : ℝ} (hle : ∀ i, holdRate Λ i ≤ η)
    {x a : S} (h : 0 < jumpPMF hΛ x a) : 0 < uniformizedPMF hΛ hle x a := by
  have hrate : 0 < holdRate Λ x := neg_pos.mpr (hΛ.2.1 x)
  have hη : 0 < η := hrate.trans_le (hle x)
  change 0 < ENNReal.ofReal (jumpP Λ x a) at h
  change 0 < ENNReal.ofReal (if a = x then 1 - holdRate Λ x / η else Λ x a / η)
  rw [ENNReal.ofReal_pos] at h ⊢
  unfold jumpP at h
  by_cases hax : a = x
  · simp [hax] at h
  · simp only [hax, if_false] at h ⊢
    have hΛpos : 0 < Λ x a := by
      by_contra hn
      push_neg at hn
      have : Λ x a / holdRate Λ x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hn hrate.le
      linarith
    exact div_pos hΛpos hη

lemma step_pos (hΛ : IsGeneratorC Λ) {η : ℝ} (hle : ∀ i, holdRate Λ i ≤ η) :
    ∀ (n : ℕ) (x y : S), 0 < ProcessingNetworks.Stability.stepIter (jumpPMF hΛ) n x y →
      0 < KellyStochasticNetworks.MaxWeight.transitionPower (uniformizedPMF hΛ hle) n x y := by
  intro n
  induction n with
  | zero =>
    intro x y h
    simp only [ProcessingNetworks.Stability.stepIter, PMF.pure_apply] at h
    simp only [KellyStochasticNetworks.MaxWeight.transitionPower]
    by_cases hxy : y = x
    · subst hxy; simp
    · simp [hxy] at h
  | succ n ih =>
    intro x y h
    simp only [ProcessingNetworks.Stability.stepIter, PMF.bind_apply] at h
    obtain ⟨a, ha⟩ : ∃ a, jumpPMF hΛ x a * ProcessingNetworks.Stability.stepIter (jumpPMF hΛ) n a y ≠ 0 := by
      by_contra hc
      push_neg at hc
      rw [ENNReal.tsum_eq_zero.mpr hc] at h
      exact lt_irrefl _ h
    rw [mul_ne_zero_iff] at ha
    have h1 := unif_pos_of_jump_pos hΛ hle (pos_iff_ne_zero.mpr ha.1)
    have h2 := ih a y (pos_iff_ne_zero.mpr ha.2)
    simp only [KellyStochasticNetworks.MaxWeight.transitionPower]
    calc (0 : ENNReal) < uniformizedPMF hΛ hle x a *
          KellyStochasticNetworks.MaxWeight.transitionPower (uniformizedPMF hΛ hle) n a y :=
          ENNReal.mul_pos h1.ne' h2.ne'
      _ ≤ _ := ENNReal.le_tsum a

end UnifIrrAux

theorem solution {S : Type*} [Countable S] [DecidableEq S] {Λ : S → S → ℝ}
    (hΛ : IsGeneratorC Λ) {η : ℝ} (hle : ∀ i, holdRate Λ i ≤ η)
    (hirr : ProcessingNetworks.Stability.Irreducible (jumpPMF hΛ)) :
    KellyStochasticNetworks.MaxWeight.Irreducible (uniformizedPMF hΛ hle) := by
  intro x y
  obtain ⟨n, hn⟩ := hirr x y
  exact ⟨n, UnifIrrAux.step_pos hΛ hle n x y hn⟩
