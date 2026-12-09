-- Prove2me | Theorems.hex_1f.hex_7d.Thm_Renaud2019_Parisian_Bridges_parisianSmoothedHJBOfPrimitive
-- name    : Renaud2019.Parisian.Bridges.parisianSmoothedHJBOfPrimitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:57:12.795191+00:00
-- url     : https://prove2.me/theorems/1f7dc72a-ea8c-57f0-8977-8e859817902c
-- title:
--   Parisian smoothed hjbof primitive
-- statement:
--   The parisian smoothed hjbof primitive step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e3.hex_a2.Thm_Renaud2019_Parisian_Bridges_continuousShiftIntegralBound
import Theorems.hex_44.hex_84.Thm_Renaud2019_Parisian_Bridges_killingPrimitiveLipschitz
import Theorems.hex_a3.hex_32.Thm_Renaud2019_Parisian_Bridges_continuousAntitoneAcrossOrigin
import Theorems.hex_c5.hex_ba.Thm_Renaud2019_Parisian_Bridges_averageDerivativeOffOrigin
import Theorems.hex_83.hex_52.Thm_Renaud2019_Parisian_Bridges_positiveAveragePrimitiveDominance
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.parisianSmoothedHJBOfPrimitive {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (g F ρ : ℝ → ℝ)
    (p q ε a b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hε : 0 < ε) (ha : a ≤ 0) (hb : 0 ≤ b)
    (hρ : Measurable ρ) (hρn : ∀ t > 0, 0 ≤ ρ t)
    (hρI : IntegrableOn ρ (Ioo 0 ε))
    (hFg : ContinuousOn (L.generator F) (Icc a b))
    (hg : Continuous g) (hgn : ∀ x, 0 ≤ g x)
    (M : ℝ) (hM : 0 ≤ M) (hGb : ∀ x, ‖g x‖ ≤ M)
    (hD : ∀ x ∈ Ioo a b, x ≠ 0 → HasDerivAt (L.generator F) (L.generator g x) x)
    (hHJB : ∀ x ∈ Ioo a b, x ≠ 0 → L.generator g x ≤ (q+(if x < 0 then p else 0))*g x)
    (hSmoothΓ : ∀ x ∈ Ioo a (b-ε),
      HasDerivAt (fun y => ∫ t in Ioo 0 ε, ρ t*(L.generator F (y+t)))
        (L.generator (fun y => ∫ t in Ioo 0 ε, ρ t*g (y+t)) x) x)
    (hρΓ : ∀ x ∈ Icc a (b-ε), IntegrableOn (fun t => ρ t*(L.generator F (x+t))) (Ioo 0 ε)) :
    ∀ x ∈ Ioo a (b-ε), L.generator (fun y => ∫ t in Ioo 0 ε, ρ t*g (y+t)) x ≤
        (q+(if x < 0 then p else 0))*(∫ t in Ioo 0 ε, ρ t*g (x+t)) := by sorry
