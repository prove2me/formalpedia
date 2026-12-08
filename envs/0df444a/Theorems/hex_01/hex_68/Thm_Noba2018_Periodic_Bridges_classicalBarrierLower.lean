-- Prove2me | Theorems.hex_01.hex_68.Thm_Noba2018_Periodic_Bridges_classicalBarrierLower
-- name    : Noba2018.Periodic.Bridges.classicalBarrierLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:17:59.763203+00:00
-- url     : https://prove2.me/theorems/0168565d-76ef-5f2d-a803-32446bc6b86f
-- title:
--   Classical barrier strategy lower bound without a first-moment hypothesis
-- statement:
--   Apply the exact Loeffen barrier strategy value for the same process and lift its admissible strategy to the classical value supremum.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_f7.hex_75.Thm_Loeffen2008_Full_proposition_one
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.classicalBarrierLower {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hSmooth : ContDiffOn ℝ 1 W (Ioi 0)) :
    ∀ x ≥ 0, ENNReal.ofReal (barrierValue W (classicalBarrier W) x) ≤ valueFunction L q x := by sorry
