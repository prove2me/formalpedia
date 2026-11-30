-- Prove2me | solution 1 for tendsto_eLpNorm_weight_sum_martingaleSeqTop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:15:37.442297+00:00
-- url     : https://prove2.me/submissions/cbee2b1d-3c02-4817-9a5b-1a08dad8f146

import Definitions.hex_31.hex_1b.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F013
import Theorems.hex_ce.hex_9f.Thm_exists_martingalPart_lim
open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology
section DenseMesh
end DenseMesh
section Estimate
section equation5
end equation5
end Estimate
section UniformIntegrability
end UniformIntegrability
section StepProcesses
end StepProcesses
variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}
theorem solution (hd : ClassD S 𝓕 P) (hs : Submartingale S 𝓕 P) :
    Tendsto (fun n ↦ eLpNorm ((weight hd hs n).weights.sum
      (fun m r ↦ r • martingaleSeqTop S 𝓕 P m) - martingaleLim hd hs) 1 P) atTop (𝓝 0) :=
  (exists_martingalPart_lim hd hs).choose_spec.choose_spec.2.2.1
