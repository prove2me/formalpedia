-- Prove2me | solution 1 for Kyprianou.Ch02.bvLevySubordinatorResidualContinuousLevyV1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T08:32:24.195779+00:00
-- url     : https://prove2.me/submissions/04960d78-62c7-4ebe-a588-ad601b42e02c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a6.hex_86.Thm_Kyprianou_Ch02_bvLevySubordinatorJumpRemovedIsLevyV1
import Theorems.hex_b4.hex_88.Thm_Kyprianou_Ch02_cadlagMonotoneEqContPlusPosJumpTsumV1
import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unusedVariables false

/-!
Wormhole (math.PR ⊕ math.CA):
- math.PR endpoint: jump-removed residual is Lévy (`JumpRemovedIsLevy`)
- math.CA endpoint: càdlàg monotone path = continuous monotone residual + jump tsum
  (`cadlagMonotoneEqContPlusPosJumpTsum`)
Glue along AE càdlàg from `IsLevyProcess` and pathwise identity `Y = C + J`.
-/

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℝ≥0 → Ω → ℝ)
    (hY : ProbabilityTheory.IsLevyProcess Y P)
    (hMono : ∀ᵐ ω ∂P, Monotone (fun t => Y t ω)) :
    let J : ℝ≥0 → Ω → ℝ := fun t ω =>
      ∑' s : Set.Ioc (0 : ℝ≥0) t,
        max (Y s.1 ω -
          Filter.limUnder (nhdsWithin s.1 (Set.Iio s.1)) (fun u => Y u ω)) 0
    let C : ℝ≥0 → Ω → ℝ := fun t ω => Y t ω - J t ω
    ProbabilityTheory.IsLevyProcess C P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => C t ω)) ∧
      (∀ᵐ ω ∂P, Monotone (fun t => C t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = C t ω + J t ω) := by
  dsimp only
  let J : ℝ≥0 → Ω → ℝ := fun t ω =>
    ∑' s : Set.Ioc (0 : ℝ≥0) t,
      max (Y s.1 ω -
        Filter.limUnder (nhdsWithin s.1 (Set.Iio s.1)) (fun u => Y u ω)) 0
  let C : ℝ≥0 → Ω → ℝ := fun t ω => Y t ω - J t ω
  refine ⟨?hLevy, ?hCont, ?hMonoC, ?hEq⟩
  · -- PR wormhole endpoint
    simpa [C, J] using
      Kyprianou.Ch02.bvLevySubordinatorJumpRemovedIsLevyV1 P Y hY hMono
  · -- CA wormhole: continuous residual on the càdlàg ∩ monotone event
    filter_upwards [hY.cadlag_ae, hMono] with ω hcad hm
    exact (Kyprianou.Ch02.cadlagMonotoneEqContPlusPosJumpTsumV1
      (fun t => Y t ω) hcad hm).1
  · filter_upwards [hY.cadlag_ae, hMono] with ω hcad hm
    exact (Kyprianou.Ch02.cadlagMonotoneEqContPlusPosJumpTsumV1
      (fun t => Y t ω) hcad hm).2
  · exact Eventually.of_forall fun ω t => by
      change Y t ω = (Y t ω - J t ω) + J t ω
      abel
