-- Prove2me | solution 1 for RefractedLevy2010.Bridges.shiftedDerivativeTailConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:47:12.953704+00:00
-- url     : https://prove2.me/submissions/24378131-1f1e-42c5-af0a-c4c90482dacd

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula
import Theorems.hex_33.hex_9b.Thm_RefractedLevy2010_Bridges_translateTailLaplace

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (hXn : ∀ n, ¬ ((Xn n).BoundedVariation ∧ (Xn n).drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (Wn : ℕ → ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hWn : ∀ n, IsScaleFunction (Xn n) q (Wn n))
    (r b y : ℝ) (rn : ℕ → ℝ) (hr : 0 < r) (hy : y ≤ b)
    (hR : Tendsto rn atTop (𝓝 r))
    (hI : IntegrableOn (fun s => Real.exp (-r*s)*W s) (Ioi (b-y)))
    (hIn : ∀ᶠ n in atTop, IntegrableOn (fun s => Real.exp (-rn n*s)*Wn n s) (Ioi (b-y)))
    (hWt : Tendsto (fun n => tailLaplace (Wn n) (rn n) (b-y))
      atTop (𝓝 (tailLaplace W r (b-y))))
    (hWb : Tendsto (fun n => Wn n (b-y)) atTop (𝓝 (W (b-y)))) :
    Tendsto (fun n => tailLaplace (fun s => deriv (Wn n) (s-y)) (rn n) b)
      atTop (𝓝 (tailLaplace (fun s => deriv W (s-y)) r b)) := by
  have hb := sub_nonneg.mpr hy
  have hShift (G : ℝ → ℝ) (u : ℝ)
      (hi : IntegrableOn (fun t => Real.exp (-u*t)*G t) (Ioi (b-y))) :
      tailLaplace (fun s => G (s-y)) u b = Real.exp (-u*y)*tailLaplace G u (b-y) := by
    have HE : -y+b = b-y := by ring
    have H := (Bridges.translateTailLaplace G u (-y) b (by rwa [HE])).2
    simpa only [sub_eq_add_neg,add_comm,HE, mul_neg,neg_mul] using H
  obtain ⟨hD,hDt⟩ := Bridges.scaleDerivativeTailFormula X hX q hq W hW (b-y) r hb hr hI
  rw [hShift _ _ hD,hDt]
  have hT := (((hR.neg.mul_const y).rexp).mul
    ((hR.mul hWt).sub (((hR.neg.mul_const (b-y)).rexp).mul hWb)))
  refine hT.congr' ?_
  filter_upwards [hIn,(tendsto_order.mp hR).1 0 hr] with n hi hn
  obtain ⟨hD',hDt'⟩ := Bridges.scaleDerivativeTailFormula (Xn n) (hXn n) q hq (Wn n) (hWn n)
    (b-y) (rn n) hb hn hi
  rw [hShift _ _ hD',hDt']
