-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvRefractedTranslatedLowerMark
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:15:50.157069+00:00
-- url     : https://prove2.me/submissions/d7ec47f3-1655-4004-8c91-53d86c3e286f

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_05.hex_6b.Thm_RefractedLevy2010_Bridges_refractedSpatialShift
import Theorems.hex_31.hex_5b.Thm_RefractedLevy2010_Bridges_bvRefractedLowerMark

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕) (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a x y : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (hy : y ≤ b) (hbx : b ≤ x) (hxa : x ≤ a) (hba : b < a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    (∫ ω, if lower U b ω < upper U a ω then
      Real.exp (-q*(lower U b ω).toReal)*W (U (lower U b ω).toNNReal ω-y) else 0 ∂P) =
      w W V δ b x y - V (x-b)/V (a-b)*w W V δ b a y := by
  let Z (t : ℝ≥0) (ω : Ω) := U t ω + -y
  have hZ := Bridges.refractedSpatialShift X δ b x (-y) U hU
  have hz : IsSolution X δ (b-y) (x-y) Z := by
    simpa only [sub_eq_add_neg] using hZ.1
  have hZl : lower Z (b-y) = lower U b := by
    simpa only [sub_eq_add_neg] using (hZ.2.1 b).2
  have hZu : upper Z (a-y) = upper U a := by
    simpa only [sub_eq_add_neg] using (hZ.2.1 a).1
  have he := Bridges.bvRefractedLowerMark X hcomplete δ (b-y) q (a-y) (x-y)
    hδ hBV hq (sub_nonneg.mpr hy) (sub_le_sub_right hbx y) (sub_le_sub_right hxa y)
    (sub_lt_sub_right hba y) W V hW hV Z hz
  rw [hZl,hZu] at he
  have hw (d : ℝ) : w W V δ (b-y) (d-y) 0 = w W V δ b d y := by
    unfold w
    simp only [sub_zero]
    let F (v : ℝ) := V (d-y-v)*deriv W v
    have ht := intervalIntegral.integral_comp_add_right (a := b) (b := d) F (-y)
    have hF (z : ℝ) : F (z + -y) = V (d-z)*deriv W (z-y) := by
      dsimp [F]
      rw [show z + -y = z-y from rfl,show d-y-(z-y)=d-z from by ring]
    rw [show (fun z : ℝ => V (d-z)*deriv W (z-y)) = (fun z : ℝ => F (z + -y)) from
      funext (fun z => (hF z).symm),ht]
    rfl
  rw [hw x,hw a,show x-y-(b-y)=x-b from by ring,show a-y-(b-y)=a-b from by ring] at he
  exact he
