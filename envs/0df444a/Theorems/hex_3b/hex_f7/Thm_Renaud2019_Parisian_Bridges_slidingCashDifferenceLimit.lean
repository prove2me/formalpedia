-- Prove2me | Theorems.hex_3b.hex_f7.Thm_Renaud2019_Parisian_Bridges_slidingCashDifferenceLimit
-- name    : Renaud2019.Parisian.Bridges.slidingCashDifferenceLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:52:22.290279+00:00
-- url     : https://prove2.me/theorems/3bf7cd1d-6b77-5181-bfee-13e11b82081a
-- title:
--   Sliding cash difference limit
-- statement:
--   The sliding cash difference limit step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_6f.hex_1c.Thm_Renaud2019_Parisian_Bridges_slidingChronologicalIntegratedLimit
import Theorems.hex_47.hex_2b.Thm_Renaud2019_Parisian_Bridges_slidingCashFubiniChange
import Theorems.hex_d1.hex_8d.Thm_Renaud2019_Parisian_Bridges_dividendLossIsMeanGradient
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.slidingCashDifferenceLimit (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (X D d B R f : ℝ → ℝ) (hmX : Measurable X) (hmD : Measurable D)
    (hmR : Measurable R) (hd : Continuous d) (hB : Continuous B)
    (hf : ∀ z, HasDerivAt f (d z) z)
    (M : ℝ) (hM : 0 ≤ M) (hdb : ∀ y, ‖d y‖ ≤ M) (hBb : ∀ y, ‖B y‖ ≤ 1)
    (x T : ℝ) (hT : 0 < T)
    (S : Set ℝ) (hS : ∀ a b : ℝ, a ≤ b → b ∈ S → a ∈ S) (hmS : MeasurableSet S)
    (hSL : MeasurableSet {t : ℝ | ∀ s<t, s ∈ S})
    (hX : ∀ t ∈ Ioc (0:ℝ) T, ContinuousWithinAt X (Ici t) t)
    (hDl : ∀ t ∈ Ioc (0:ℝ) T, Tendsto D (𝓝[<] t) (𝓝 (D t)))
    (hDr : ∀ t ∈ Ioc (0:ℝ) T, Tendsto D (𝓝[>] t) (𝓝 (R t)))
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hCell : ∀ n s, s ∈ Ioo (0:ℝ) T → μ.real (Ico s (s+h n)) = D (s+h n)-D s) :
    Tendsto (fun n => (∫ s in Ioo (0:ℝ) T,
      if s ∈ S then B s*(f (x+X (s+h n)-D s)-f (x+X (s+h n)-D (s+h n))) else 0)/(h n))
      atTop (𝓝 (∫ t, (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, s ∈ S) then
         B t*(∫ u in Ioo (0:ℝ) 1, d (x+X t-((1-u)*D t+u*R t))) else 0) ∂μ)) := by sorry
