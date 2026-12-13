-- Prove2me | solution 1 for RefractedLevy2010.Bridges.upperRatioStrongApproxConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:59:41.321102+00:00
-- url     : https://prove2.me/submissions/6695cee9-9afb-4e5a-befc-2491e0e12e41

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d9.hex_3f.Thm_RefractedLevy2010_Bridges_scalePairUOCConvergence
import Theorems.hex_81.hex_47.Thm_RefractedLevy2010_Bridges_refractedKernelBandShape
import Theorems.hex_55.hex_56.Thm_RefractedLevy2010_Bridges_refractionWConvergence
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b a x q : ℝ) (hδ : Standing X δ) (hq : 0 < q)
    (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) (Xn : ∀ n,SpectrallyNegativeLevy P (𝓕n n))
    (hA : StrongApprox X Xn δ)
    (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction (Xn n) q (Wn n))
    (hVn : ∀ n, IsScale (fun θ => (Xn n).ψ θ-δ*θ) q (Vn n)) :
    Tendsto (fun n => w (Wn n) (Vn n) δ b x 0/w (Wn n) (Vn n) δ b a 0) atTop
      (𝓝 (w W V δ b x 0 / w W V δ b a 0)) := by
  obtain ⟨hWp,hVp,hUniform⟩ := Bridges.scalePairUOCConvergence X δ hδ hUBV 𝓕n Xn hA q hq W V hW hV Wn Vn hWn hVn
  have hXno : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  obtain ⟨Y,_,hσ,hν,hψ,hdY⟩ := Bridges.subtractDeterministicDrift X δ
  have hYno : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun H => by
    have hBV : X.BoundedVariation := by
      simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using H.1
    have hYd : 0 < Y.drift := by rw [hdY]; exact sub_pos.mpr (hδ.2 hBV)
    exact hYd.not_ge H.2
  have shifted (s : ℝ) (F : ℝ → ℝ) (hF : IsScale (fun θ => X.ψ θ-δ*θ) s F) :
      IsScaleFunction Y s F := by
    refine ⟨hF.1,hF.2.1,hF.2.2.1,hF.2.2.2.1,?_⟩
    intro θ hθ H
    simpa only [hψ,neg_mul] using hF.2.2.2.2 θ hθ (by simpa only [hψ] using H)
  choose Yn hYn hσn hνn hψn hdn using (fun n => Bridges.subtractDeterministicDrift (Xn n) δ)
  have hXnpos (n : ℕ) : ¬ ((Xn n).BoundedVariation ∧ (Xn n).drift ≤ 0) :=
    fun H => ((hA.1 n).2.1.trans ((hA.1 n).2.2 H.1)).not_ge H.2
  have hYnpos (n : ℕ) : ¬ ((Yn n).BoundedVariation ∧ (Yn n).drift ≤ 0) := by
    intro H
    have hd : 0 < (Yn n).drift := by
      rw [hdn]
      exact sub_pos.mpr ((hA.1 n).2.2 (hA.1 n).1)
    exact hd.not_ge H.2
  have hShiftN (n : ℕ) : IsScaleFunction (Yn n) q (Vn n) := by
    have hF := hVn n
    refine ⟨hF.1,hF.2.1,hF.2.2.1,hF.2.2.2.1,?_⟩
    intro t ht H
    simpa only [hψn,neg_mul] using hF.2.2.2.2 t ht (by simpa only [hψn] using H)
  have hWu (c d : ℝ) (hc : 0 ≤ c) (_ : c ≤ d) : TendstoUniformlyOn Wn W atTop (Icc c d) :=
    (hUniform _ (fun _ hu => hc.trans hu.1) isCompact_Icc).1
  have hVu (c d : ℝ) (hc : 0 ≤ c) (_ : c ≤ d) : TendstoUniformlyOn Vn V atTop (Icc c d) :=
    (hUniform _ (fun _ hu => hc.trans hu.1) isCompact_Icc).2
  have hWm (n : ℕ) : Monotone (Wn n) := (Bridges.classicalScaleGlobalShape (Wn n)
    (hWn n).1 (hWn n).2.1 (hWn n).2.2.1 (hWn n).2.2.2.1).2.1
  have hWmon := (Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1).2.1
  have hVnon := (Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).2.2
  have hw (t y : ℝ) (hy : y ≤ b) : Tendsto (fun n => w (Wn n) (Vn n) δ b t y) atTop (𝓝 (w W V δ b t y)) :=
    Bridges.refractionWConvergence W V Wn Vn δ b t y hy hV.1 (fun n => (hVn n).1)
      hWp hWm (Bridges.scaleAbsolutelyContinuous X hXno q hq.le W hW)
      (fun n => Bridges.scaleAbsolutelyContinuous (Xn n) (hXnpos n) q hq.le (Wn n) (hWn n))
      (Bridges.scaleAbsolutelyContinuous Y hYno q hq.le V (shifted _ _ hV))
      (fun n => Bridges.scaleAbsolutelyContinuous (Yn n) (hYnpos n) q hq.le (Vn n) (hShiftN n))
      hWu hVu
  have hWa := Bridges.scalePositiveOnInterior X hXno q hq.le W hW a ha
  have hwa : 0 < w W V δ b a 0 := by
    have hI : 0 ≤ ∫ z in b..a,V (a-z)*deriv W z :=
      intervalIntegral.integral_nonneg hba (fun z _ => mul_nonneg (hVnon _) hWmon.deriv_nonneg)
    simpa only [w,sub_zero] using hWa.trans_le (le_add_of_nonneg_right (mul_nonneg hδ.1.le hI))
  let R (n : ℕ) := w (Wn n) (Vn n) δ b x 0/w (Wn n) (Vn n) δ b a 0
  let R₀ := w W V δ b x 0/w W V δ b a 0
  exact (hw x 0 hb).div (hw a 0 hb) hwa.ne'
