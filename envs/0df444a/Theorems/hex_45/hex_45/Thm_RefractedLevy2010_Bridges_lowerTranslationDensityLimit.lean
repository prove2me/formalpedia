-- Prove2me | Theorems.hex_45.hex_45.Thm_RefractedLevy2010_Bridges_lowerTranslationDensityLimit
-- name    : RefractedLevy2010.Bridges.lowerTranslationDensityLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:21:53.428162+00:00
-- url     : https://prove2.me/theorems/4545bd1c-a952-59c3-8f61-34bc46857465
-- title:
--   Translated lower-killed densities approach the full density locally
-- statement:
--   Use the normalized numerator and denominator limits, and a uniform bound on compact observation intervals.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.lowerTranslationDensityLimit (W V : ℝ → ℝ) (δ b x p r : ℝ) (hδ : 0 < δ) (hp : 0 < p) (hpr : p < r)
    (hW : Monotone W) (hWn : ∀ x, 0 ≤ W x)
    (hVn : ∀ x, 0 ≤ V x) (hV0 : ∀ x < 0, V x = 0)
    (hI : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi 0))
    (an : ℕ → ℝ) (hAn : Tendsto an atTop atTop) (hPos : ∀ n, 0 < W (an n))
    (hNum : Tendsto (fun n => w W V δ (b+an n) (x+an n) 0/W (an n)) atTop (𝓝 (h V δ b p x)))
    (hDen : Tendsto (fun n => Real.exp (r*an n)/W (an n)*tailLaplace (deriv W) r (an n+b)) atTop
      (𝓝 (p*Real.exp ((p-r)*b)/(r-p)))) :
    (∀ y, Tendsto (fun n => downDensity W V δ (b+an n) r (x+an n) (y+an n)) atTop
      (𝓝 (fullDensity W V δ b p r x y))) ∧
    ∀ l u : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y ∈ Icc l u,
      downDensity W V δ (b+an n) r (x+an n) (y+an n) ≤ C  := by sorry
