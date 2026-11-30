-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_prepayment_upper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T08:21:59.152018+00:00
-- url     : https://prove2.me/submissions/4a110da7-1375-41d8-a0db-4906c8502d44

import Mathlib
import Theorems.hex_af.hex_64.Thm_AvramDividend_Classical_avram_p3_2_original_controlled_left_prestate_explicit_source_eq
import Theorems.hex_ff.hex_d7.Thm_AvramDividend_Classical_avram_locmoll_band_left_limit_cap
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ) (C : ℝ≥0∞)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (δ R : ℝ) (hxR : x < R) (θ : Ω → ℝ≥0)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R) :
    ∀ ω s, s ≤ θ ω → riskProcess X x D s ω ≤ R := by 
  intro ω s hs
  by_cases hz : s = 0
  · subst s
    simpa [riskProcess,X.X_zero,hD.1.1.1 ω] using hxR.le
  · have hp : 0 < s := pos_iff_ne_zero.mpr hz
    obtain ⟨l,hl⟩ := X.leftLim ω s hp
    have hleft := avram_p3_2_original_controlled_left_prestate_explicit_source_eq X x D hD.1.1 ω s hp l hl
    have hband := (avram_locmoll_band_left_limit_cap X x C D hD δ R θ hprefix ω s hp hs).1.2
    rw [hleft] at hband
    have hXle := X.noPosJumps ω s l hp hl
    change x + X.X s ω - D s ω ≤ R
    linarith
