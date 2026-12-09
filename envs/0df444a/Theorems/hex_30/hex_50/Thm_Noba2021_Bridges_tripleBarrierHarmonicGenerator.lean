-- Prove2me | Theorems.hex_30.hex_50.Thm_Noba2021_Bridges_tripleBarrierHarmonicGenerator
-- name    : Noba2021.Bridges.tripleBarrierHarmonicGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:33:45.431814+00:00
-- url     : https://prove2.me/theorems/305065b3-ac8e-5c6e-872a-71e8ef3c9202
-- title:
--   Triply averaged generator of the actual barrier payoff vanishes in the interior
-- statement:
--   Barrier cash harmonicity holds on a shared relative exit clock for all required positive translations. Smooth the payoff three times, compare stopped and free expectations, then commute the generator with averaging.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fa.hex_cd.Thm_Noba2021_Bridges_relativeBandExitClock
import Theorems.hex_d4.hex_e2.Thm_Noba2021_Bridges_stoppedRelativeBarrierHarmonic
import Theorems.hex_17.hex_ff.Thm_Noba2021_Bridges_smoothStoppedHarmonicGenerator
import Theorems.hex_d6.hex_13.Thm_Noba2021_Bridges_averageRetainsStoppedHarmonicLocally
import Theorems.hex_3e.hex_cb.Thm_Noba2021_Bridges_triplePositiveAverageRegularity
import Theorems.hex_3f.hex_7c.Thm_Noba2021_Bridges_positiveAverageRetainsClass
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Theorems.hex_64.hex_87.Thm_Noba2021_Bridges_positiveAverageGeneratorExact
import Theorems.hex_90.hex_e6.Thm_Noba2021_Bridges_stoppedCoordinateDominatedBySup
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.tripleBarrierHarmonicGenerator {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (a q β δ ε : ℝ) (ha : 0 < a) (hq : 0 < q) (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε)
    (d e : ℝ → ℝ)
    (h₁ : Cline1 (v M q β a) d) (h₂ : ¬ BV M → Cline2 (v M q β a) d e)
    (hs : Slopes (v M q β a) β) (x : ℝ) (hx : δ ≤ x) (hxa : x+6*ε ≤ a-δ) :
    let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
    let H (y : ℝ) := generator M (v M q β a) d e y-q*v M q β a y
    A (A (A H)) x=0 := by sorry
