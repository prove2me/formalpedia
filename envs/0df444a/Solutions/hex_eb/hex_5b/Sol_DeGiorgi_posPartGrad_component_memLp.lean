-- Prove2me | solution 1 for DeGiorgi.posPartGrad_component_memLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:45:00.814448+00:00
-- url     : https://prove2.me/submissions/db425606-3242-4b59-97a0-e0c0a72787db

import Definitions.hex_be.hex_8a.Def_DeGiorgi_SobolevSpace_Approximation
import Definitions.hex_84.hex_d6.Def_DeGiorgi_SobolevSpace_PositivePartPrelude
import Theorems.hex_1f.hex_02.Thm_DeGiorgi_indicator_component_memLp

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} {u : E → ℝ}
    (hw : MemW1pWitness 2 u Ω) (i : Fin d) :
    MemLp (fun x => (if 0 < u x then hw.weakGrad x else 0) i) 2
      (volume.restrict Ω) := by
  let _ := (inferInstance : NeZero d)
  convert
    indicator_component_memLp hw.memLp.aemeasurable (hw.weakGrad_component_memLp i) using 1
  ext x
  by_cases hx : 0 < u x
  · simp [hx]
  · simp [hx]
end DeGiorgi
