-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalValueOfStanding
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:41:52.852479+00:00
-- url     : https://prove2.me/submissions/c8b1c908-dc12-4e1d-9cea-94a8d84a62f6

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_54.hex_5c.Thm_AvramDividend_Classical_barrier_cstar_optimal
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : L.Standing)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hSmooth : 0 < L.σ ∨ L.BoundedVariation ∨ ContDiffOn ℝ 2 (vcstar W) (Ioi 0))
    (hGen : ∀ x > classicalBarrier W, L.GeneratorIntegrable (vcstar W) x ∧
      discountedGenerator L q (vcstar W) x ≤ 0) :
    ∀ x ≥ 0, valueFunction L q x =
      ENNReal.ofReal (barrierValue W (classicalBarrier W) x) := by
  intro x hx
  exact ((barrier_cstar_optimal L hL q hq W hW hSmooth).2.2 hGen x hx).2
