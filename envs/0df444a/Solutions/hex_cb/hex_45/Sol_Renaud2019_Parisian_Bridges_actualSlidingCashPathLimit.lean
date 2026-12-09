-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.actualSlidingCashPathLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:02:22.718502+00:00
-- url     : https://prove2.me/submissions/6b50d397-1c5e-4e83-81f0-2de79484a22e

import Theorems.hex_b6.hex_1a.Thm_Renaud2019_Parisian_Bridges_realProjectedPaymentPaths
import Theorems.hex_af.hex_f5.Thm_Renaud2019_Parisian_Bridges_dividendIcoMassDifference
import Theorems.hex_52.hex_e8.Thm_Renaud2019_Parisian_Bridges_dividendFixedHorizonMeasure
import Theorems.hex_3b.hex_f7.Thm_Renaud2019_Parisian_Bridges_slidingCashDifferenceLimit
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (ω : Ω)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hmax : ∀ n, h n ≤ 1) (hlim : Tendsto h atTop (𝓝 0))
    (d B f : ℝ → ℝ) (hd : Continuous d) (hB : Continuous B)
    (hf : ∀ z, HasDerivAt f (d z) z)
    (M : ℝ) (hM : 0 ≤ M) (hdb : ∀ y, ‖d y‖ ≤ M) (hBb : ∀ y, ‖B y‖ ≤ 1)
    (x T : ℝ) (hT : 0 < T)
    (S : Set ℝ) (hS : ∀ a b : ℝ, a ≤ b → b ∈ S → a ∈ S) (hmS : MeasurableSet S)
    (hSL : MeasurableSet {t : ℝ | ∀ s<t, s ∈ S}) :
    let X (s : ℝ) := L.X s.toNNReal ω
    let l (s : ℝ) := D s.toNNReal ω
    let r (s : ℝ) := rightLimit D s.toNNReal ω
    Tendsto (fun n => (∫ s in Ioo (0:ℝ) T,
        if s ∈ S then B s*(f (x+X (s+h n)-l s)-f (x+X (s+h n)-l (s+h n))) else 0)/(h n))
      atTop (𝓝 (∫ t, (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, s ∈ S) then
         B t*(∫ u in Ioo (0:ℝ) 1, d (x+X t-((1-u)*l t+u*r t))) else 0)
          ∂(dividendMeasure D ω).restrict (Icc 0 (T+1)))) := by
  dsimp only
  let X (s : ℝ) := L.X s.toNNReal ω
  let l (s : ℝ) := D s.toNNReal ω
  let r (s : ℝ) := rightLimit D s.toNNReal ω
  let μ := (dividendMeasure D ω).restrict (Icc 0 (T+1))
  have hTf : 0 ≤ T+1 := by linarith
  obtain ⟨_,hμ,hCell⟩ := Renaud2019.Parisian.Bridges.dividendFixedHorizonMeasure D hD ω (T+1) hTf
  letI : IsFiniteMeasure μ := hμ
  obtain ⟨hXm,hDl,hRm,hXc,hLc,hRc⟩ := Renaud2019.Parisian.Bridges.realProjectedPaymentPaths L D hD ω
  apply Renaud2019.Parisian.Bridges.slidingCashDifferenceLimit h hh hlim X l d B r f
    hXm hDl.measurable hRm hd hB hf M hM hdb hBb x T hT S hS hmS hSL
    (fun s hs => hXc s hs.1.le) (fun s hs => hLc s hs.1) (fun s hs => hRc s hs.1.le) μ
  intro n s hs
  have H := Renaud2019.Parisian.Bridges.dividendIcoMassDifference D hD ω s.toNNReal
    (s+h n).toNNReal (Real.toNNReal_mono (by linarith [hh n]))
  rw [Measure.real_def,hCell s (s+h n) hs.1.le (by linarith [hs.2,hmax n])]
  rw [Measure.real_def,Real.coe_toNNReal _ hs.1.le,
    Real.coe_toNNReal _ (by linarith [hs.1,hh n])] at H
  exact H
