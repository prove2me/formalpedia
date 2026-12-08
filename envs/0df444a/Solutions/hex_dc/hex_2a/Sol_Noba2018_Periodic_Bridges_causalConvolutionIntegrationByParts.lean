-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.causalConvolutionIntegrationByParts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:51:43.579484+00:00
-- url     : https://prove2.me/submissions/ab6e40b0-75b9-4044-bb40-369ca88f17de

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set intervalIntegral
noncomputable section
set_option autoImplicit false

theorem solution (V V' f f' : ℝ → ℝ) (b s : ℝ) (hs : 0 < s)
    (hV : ContinuousOn V (Icc 0 s)) (hVD : ∀ t ∈ Ioo (0:ℝ) s, HasDerivAt V (V' t) t)
    (hVI : IntervalIntegrable V' volume 0 s)
    (hf : ContinuousOn f (Icc b (b+s)))
    (hfD : ∀ t ∈ Ioo b (b+s), HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Icc b (b+s))) :
    V s * f b + (∫ t in (0:ℝ)..s, V t*f' (b+s-t)) =
      V 0 * f (b+s)+(∫ t in (0:ℝ)..s, V' t*f (b+s-t)) := by
  let G (t : ℝ) := f (b+s-t)
  let G' (t : ℝ) := -f' (b+s-t)
  have hm : MapsTo (fun t : ℝ => b+s-t) (Icc 0 s) (Icc b (b+s)) := by
    intro t ht
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hc : ContinuousOn G (Icc 0 s) :=
    hf.comp (continuous_const.sub continuous_id).continuousOn hm
  have hc' : ContinuousOn G' (Icc 0 s) :=
    (hf'.comp (continuous_const.sub continuous_id).continuousOn hm).neg
  have hD (t : ℝ) (ht : t ∈ Ioo (0:ℝ) s) : HasDerivAt G (G' t) t := by
    have H := (hfD (b+s-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩).comp t
      ((hasDerivAt_id t).const_sub (b+s))
    simpa [G,G',Function.comp_def,mul_neg] using H
  have hi : IntervalIntegrable G' volume 0 s := hc'.intervalIntegrable_of_Icc hs.le
  have hVGi : IntervalIntegrable (fun t => V' t*G t) volume 0 s :=
    hVI.mul_continuousOn (by simpa only [uIcc_of_le hs.le] using hc)
  have hVG'i : IntervalIntegrable (fun t => V t*G' t) volume 0 s :=
    hi.continuousOn_mul (by simpa only [uIcc_of_le hs.le] using hV)
  have H := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (by simpa only [uIcc_of_le hs.le] using hV)
    (by simpa only [uIcc_of_le hs.le] using hc)
    (by simpa only [min_eq_left hs.le,max_eq_right hs.le] using hVD)
    (by simpa only [min_eq_left hs.le,max_eq_right hs.le] using hD)
    hVI hi
  rw [intervalIntegral.integral_add hVGi hVG'i] at H
  have he (t : ℝ) : V t*G' t = -(V t*f' (b+s-t)) := by dsimp [G']; ring
  simp_rw [he] at H
  rw [intervalIntegral.integral_neg] at H
  have hGs : G s = f b := by simp [G]
  have hG0 : G 0 = f (b+s) := by simp [G]
  rw [hGs,hG0] at H
  dsimp [G] at H
  linarith
