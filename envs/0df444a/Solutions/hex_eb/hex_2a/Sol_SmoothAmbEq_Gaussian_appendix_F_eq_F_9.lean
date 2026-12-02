-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.appendix_F_eq_F_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:12:08.976017+00:00
-- url     : https://prove2.me/submissions/da48181c-f478-43f0-ad50-4f5f3780bbc8

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate
import Theorems.hex_55.hex_bd.Thm_SmoothAmbEq_Gaussian_appendix_F_transformed_system

open Set
open SmoothAmbEq.Gaussian

namespace EqF9

/-- `G(x) = x/(1+x) + α/(α-1) log(1+x) - 1/(α-1) log(1+αx)`. -/
noncomputable def G (α x : ℝ) : ℝ :=
  x / (1 + x) + α / (α - 1) * Real.log (1 + x) - 1 / (α - 1) * Real.log (1 + α * x)

lemma G_deriv {α x : ℝ} (hα : α ≠ 1) (h1 : 0 < 1 + x) (h2 : 0 < 1 + α * x) :
    HasDerivAt (G α) ((1 + 2 * α * x + α * x ^ 2) / ((1 + x) ^ 2 * (1 + α * x))) x := by
  have hα' : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have d1 : HasDerivAt (fun x => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
  have d2 : HasDerivAt (fun x => 1 + α * x) α x := by
    simpa using ((hasDerivAt_id x).const_mul α).const_add 1
  have hq := (hasDerivAt_id x).div d1 h1.ne'
  have hl1 := d1.log h1.ne'
  have hl2 := d2.log h2.ne'
  have h := (hq.add (hl1.const_mul (α / (α - 1)))).sub (hl2.const_mul (1 / (α - 1)))
  refine h.congr_deriv ?_
  simp only [id]
  have h2' : 1 + x * α ≠ 0 := by rw [mul_comm]; exact h2.ne'
  have h1' : 1 + x ≠ 0 := h1.ne'
  have h2'' : 1 + α * x ≠ 0 := h2.ne'
  field_simp
  ring

lemma G_zero (α : ℝ) : G α 0 = 0 := by simp [G]

lemma exp_G {α x : ℝ} (h1 : 0 < 1 + x) (h2 : 0 < 1 + α * x) :
    Real.exp (G α x) = Real.exp (x / (1 + x)) * (1 + x) ^ (α / (α - 1))
      * (1 + α * x) ^ (-(1 / (α - 1))) := by
  rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, ← Real.exp_add, ← Real.exp_add]
  congr 1; simp only [G]; ring

theorem eq_F_9 (M : Model) (m₂ m₃ : ℝ → ℝ) (h : SolvesODE516 M m₂ m₃) (hα : M.α ≠ 1)
    (h1 : ∀ t ∈ Icc 0 M.T, 0 < 1 + M.ζ t * m₂ t)
    (h2 : ∀ t ∈ Icc 0 M.T, 0 < 1 + M.α * (M.ζ t * m₂ t)) :
    ∀ t ∈ Icc 0 M.T, (M.ζ t)⁻¹ - M.α * m₃ t
      = (M.ζ M.T)⁻¹ * Real.exp (M.ζ t * m₂ t / (1 + M.ζ t * m₂ t))
        * (1 + M.ζ t * m₂ t) ^ (M.α / (M.α - 1))
        * (1 + M.α * (M.ζ t * m₂ t)) ^ (-(1 / (M.α - 1))) := by
  obtain ⟨hder, hT2, hT3⟩ := appendix_F_transformed_system M m₂ m₃ h
  have hpos := h.1
  have hσ := M.hσ
  set x := fun s => M.ζ s * m₂ s with hx
  set y := fun s => (M.ζ s)⁻¹ - M.α * m₃ s with hy
  set Φ := fun s => Real.log (y s) - G M.α (x s) with hΦ
  have hΦd : ∀ s ∈ Icc 0 M.T, HasDerivWithinAt Φ 0 (Icc 0 M.T) s := by
    intro s hs
    obtain ⟨-, -, dx, dy⟩ := hder s hs
    have hy0 : 0 < y s := hpos s hs
    have hG := (G_deriv hα (h1 s hs) (h2 s hs)).comp_hasDerivWithinAt s dx
    have hL := dy.log hy0.ne'
    refine (hL.sub hG).congr_deriv ?_
    have e1 : 0 < 1 + M.ζ s * m₂ s := h1 s hs
    have e2 : 0 < 1 + M.α * (M.ζ s * m₂ s) := h2 s hs
    have e3 : 0 < (M.ζ s)⁻¹ - M.α * m₃ s := hpos s hs
    simp only [hx, hy]
    have f1 : 1 + M.α * M.ζ s * m₂ s ≠ 0 := by rw [mul_assoc]; exact e2.ne'
    have f2 : -(M.α * m₃ s) + (M.ζ s)⁻¹ ≠ 0 := by rw [neg_add_eq_sub]; exact e3.ne'
    have f3 : 1 + M.ζ s * m₂ s ≠ 0 := e1.ne'
    have f4 : (M.ζ s)⁻¹ - M.α * m₃ s ≠ 0 := e3.ne'
    have f5 : 1 + M.α * (M.ζ s * m₂ s) ≠ 0 := e2.ne'
    have f6 : M.σ ≠ 0 := hσ.ne'
    field_simp
    ring
  have hdiff : DifferentiableOn ℝ Φ (Icc 0 M.T) := fun s hs => (hΦd s hs).differentiableWithinAt
  have hconst := constant_of_derivWithin_zero hdiff
    (fun s hs => (hΦd s (Ico_subset_Icc_self hs)).derivWithin
      (uniqueDiffOn_Icc M.hT s (Ico_subset_Icc_self hs)))
  intro t ht
  have hTm : M.T ∈ Icc 0 M.T := ⟨M.hT.le, le_rfl⟩
  have e := (hconst t ht).trans (hconst M.T hTm).symm
  have hxT : x M.T = 0 := hT2
  have hyT : y M.T = (M.ζ M.T)⁻¹ := hT3
  simp only [hΦ, hxT, G_zero, sub_zero, hyT] at e
  have hy0 : 0 < y t := hpos t ht
  have hyt : y t = Real.exp (Real.log (M.ζ M.T)⁻¹ + G M.α (x t)) := by
    rw [← e, sub_add_cancel, Real.exp_log hy0]
  have hζT : 0 < (M.ζ M.T)⁻¹ := by
    have := hpos M.T hTm; rw [hT3] at this; exact this
  calc (M.ζ t)⁻¹ - M.α * m₃ t = y t := rfl
    _ = (M.ζ M.T)⁻¹ * Real.exp (G M.α (x t)) := by
        rw [hyt, Real.exp_add, Real.exp_log hζT]
    _ = _ := by
        rw [exp_G (h1 t ht) (h2 t ht)]; ring

end EqF9

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (m₂ m₃ : ℝ → ℝ) (h : SolvesODE516 M m₂ m₃)
    (hα : M.α ≠ 1)
    (h1 : ∀ t ∈ Icc 0 M.T, 0 < 1 + M.ζ t * m₂ t)
    (h2 : ∀ t ∈ Icc 0 M.T, 0 < 1 + M.α * (M.ζ t * m₂ t)) :
    ∀ t ∈ Icc 0 M.T, (M.ζ t)⁻¹ - M.α * m₃ t
      = (M.ζ M.T)⁻¹ * Real.exp (M.ζ t * m₂ t / (1 + M.ζ t * m₂ t))
        * (1 + M.ζ t * m₂ t) ^ (M.α / (M.α - 1))
        * (1 + M.α * (M.ζ t * m₂ t)) ^ (-(1 / (M.α - 1))) :=
  EqF9.eq_F_9 M m₂ m₃ h hα h1 h2
