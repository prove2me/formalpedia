-- Prove2me | Theorems.hex_19.hex_97.Thm_MultiPeriod_argminSet_nonempty
-- name    : MultiPeriod.argminSet_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T08:30:25.333129+00:00
-- url     : https://prove2.me/theorems/19978b2d-3adf-4e68-9d95-1a8d786928e7
-- title:
--   Multi Period: argmin Set nonempty
-- statement:
--   The argmin correspondence has nonempty values: the objective attains
--       its infimum on the nonempty compact fiber.
--
--   Source: https://github.com/MaxWellApexLab/BicausalOT-palomar/blob/3fe500ff64a75d7ab71b474d0c656d5471f62992/BicausalOT/LscBellman.lean#L261-L271
-- source:
--   https://github.com/MaxWellApexLab/BicausalOT-palomar/blob/3fe500ff64a75d7ab71b474d0c656d5471f62992/BicausalOT/LscBellman.lean#L261-L271

import Definitions.hex_41.hex_5a.Def_BicausalOT_MeasurableStrategy
import Definitions.hex_f6.hex_f7.Def_BicausalOT_DescriptiveSetTheory_CouplingsUHC
import Definitions.hex_78.hex_33.Def_BicausalOT_DescriptiveSetTheory_LscIntegral
import Definitions.hex_52.hex_7b.Def_BicausalOT_DescriptiveSetTheory_MeasurableSelection
import Definitions.hex_32.hex_f1.Def_BicausalOT_LscBellman
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
open MultiPeriod
variable {X Y : ℕ → Type*}
  [∀ n, TopologicalSpace (X n)] [∀ n, PolishSpace (X n)]
  [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
  [∀ n, TopologicalSpace (Y n)] [∀ n, PolishSpace (Y n)]
  [∀ n, MeasurableSpace (Y n)] [∀ n, BorelSpace (Y n)]
variable (κμP : (t : ℕ) → XHist X t → ProbabilityMeasure (X (t + 1)))
variable (κνP : (t : ℕ) → YHist Y t → ProbabilityMeasure (Y (t + 1)))
variable (c : (t : ℕ) → PairHist X Y t → ℝ≥0∞)

theorem MultiPeriod.argminSet_nonempty (t : ℕ)
    {F : PairHist X Y t × WeakP (X (t + 1) × Y (t + 1)) → ℝ≥0∞}
    (hF : LowerSemicontinuous F) (h : PairHist X Y t) :
    (argminSet κμP κνP t F h).Nonempty := by sorry
