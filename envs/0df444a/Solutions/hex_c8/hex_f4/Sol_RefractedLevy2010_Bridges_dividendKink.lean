-- Prove2me | solution 1 for RefractedLevy2010.Bridges.dividendKink
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:50:10.755693+00:00
-- url     : https://prove2.me/submissions/27f00b86-7626-4e74-a227-d3c65bded710

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_6d.hex_a5.Thm_RefractedLevy2010_Bridges_boundaryConvolutionSlope

open MeasureTheory Set RefractedLevy2010

theorem solution (W V : ℝ → ℝ) (q δ b r : ℝ)
    (hq : q ≠ 0) (hδ : δ ≠ 0) (hb : 0 < b)
    (hV0 : ∀ y < 0, V y = 0) (hVc : ContinuousOn V (Ici 0))
    (hWc : ContDiffOn ℝ 1 W (Ioi 0))
    (hD : r * Real.exp (r*b) * tailLaplace (deriv W) r b ≠ 0) :
    DifferentiableAt ℝ (dividendFormula W V q δ b r) b ↔
      V 0 = 0 ∨ r * Real.exp (r*b) * tailLaplace (deriv W) r b = deriv W b := by
  let D := r * Real.exp (r*b) * tailLaplace (deriv W) r b
  let A : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..(x-b), V y
  let B : ℝ → ℝ := fun x => ∫ y in b..x, V (x-y)*deriv W y
  have hFormula : dividendFormula W V q δ b r =
      fun x => -δ * A x + (W x + δ * B x)/D := by
    funext x
    dsimp [dividendFormula,Z,w,A,B,D]
    rw [sub_zero]
    field_simp [hq]
    <;> ring
  have hDer : ContinuousOn (deriv W) (Ioi 0) :=
    hWc.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  obtain ⟨hB0,hBr⟩ := RefractedLevy2010.Bridges.boundaryConvolutionSlope V (deriv W) b (b/2)
    (by linarith) hV0 hVc (hDer.mono (fun x hx => (half_pos hb).trans_le hx))
  obtain ⟨hA0,hAr⟩ := RefractedLevy2010.Bridges.boundaryConvolutionSlope V (fun _ => 1) b
    (b-1) (by linarith) hV0 hVc continuousOn_const
  have hAeq : (fun x => ∫ y in b..x, V (x-y)*(1 : ℝ)) = A := by
    funext x
    simp only [mul_one,A]
    rw [intervalIntegral.integral_comp_sub_left,sub_self]
  rw [hAeq] at hAr
  have hA0' (x : ℝ) (hx : x ≤ b) : A x = 0 := by
    rw [← hAeq]
    exact hA0 x hx
  have hAl : HasDerivWithinAt A 0 (Iic b) b :=
    (hasDerivWithinAt_const b (Iic b) (0 : ℝ)).congr hA0' (hA0' b le_rfl)
  have hBl : HasDerivWithinAt B 0 (Iic b) b :=
    (hasDerivWithinAt_const b (Iic b) (0 : ℝ)).congr hB0 (hB0 b le_rfl)
  have hW := ((hWc.differentiableOn (by norm_num) b hb).differentiableAt
    (Ioi_mem_nhds hb)).hasDerivAt
  have hL : HasDerivWithinAt (dividendFormula W V q δ b r) (deriv W b / D) (Iic b) b := by
    rw [hFormula]
    have hp := (hAl.const_mul (-δ)).add ((hW.hasDerivWithinAt.add (hBl.const_mul δ)).div_const D)
    simp only [mul_zero, zero_add, add_zero] at hp
    exact hp.congr (fun _ _ => rfl) rfl
  have hR : HasDerivWithinAt (dividendFormula W V q δ b r)
      (-δ * V 0 + (deriv W b + δ * (V 0 * deriv W b))/D) (Ici b) b := by
    rw [hFormula]
    have hp : HasDerivWithinAt _ _ (Ici b) b :=
      (hAr.const_mul (-δ)).add ((hW.hasDerivWithinAt.add (hBr.const_mul δ)).div_const D)
    simp only [mul_one] at hp
    exact hp.congr (fun _ _ => rfl) rfl
  have hD' : D ≠ 0 := hD
  have hcancel :
      (-δ * V 0 + (deriv W b + δ * (V 0 * deriv W b))/D) - deriv W b/D =
        δ * V 0 * (deriv W b - D) / D := by field_simp [hD']; ring
  constructor
  · intro h
    have hdl := h.hasDerivAt.hasDerivWithinAt (s := Iic b)
    have hdr := h.hasDerivAt.hasDerivWithinAt (s := Ici b)
    have hl := hdl.derivWithin (uniqueDiffWithinAt_Iic b)
    have hr := hdr.derivWithin (uniqueDiffWithinAt_Ici b)
    have he := (hR.derivWithin (uniqueDiffWithinAt_Ici b)).symm.trans
      (hr.trans (hl.symm.trans (hL.derivWithin (uniqueDiffWithinAt_Iic b))))
    have hz : δ * V 0 * (deriv W b - D) / D = 0 := by rw [← hcancel,he,sub_self]
    rcases (div_eq_zero_iff.mp hz).resolve_right hD with H
    rcases mul_eq_zero.mp H with H | H
    · exact Or.inl ((mul_eq_zero.mp H).resolve_left hδ)
    · exact Or.inr (sub_eq_zero.mp H).symm
  · intro h
    have hz : δ * V 0 * (deriv W b-D) / D = 0 := by
      rcases h with h | h
      · simp [h]
      · change D = deriv W b at h
        simp [h]
    have he := sub_eq_zero.mp (hcancel.trans hz)
    rw [he] at hR
    have H := hL.union hR
    rw [Iic_union_Ici] at H
    exact (H.hasDerivAt Filter.univ_mem).differentiableAt
