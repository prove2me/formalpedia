-- Prove2me | Theorems.hex_1e.hex_8f.Thm_Kyprianou_Ch08_StageB_p2m810_inf_cycle_path_lower_bound
-- name    : Kyprianou.Ch08.StageB.p2m810_inf_cycle_path_lower_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T17:15:51.228043+00:00
-- url     : https://prove2.me/theorems/1e8fb44b-8552-5335-ad68-4efa851e2a76
-- title:
--   Kyprianou.Ch08.StageB.p2m810_inf_cycle_path_lower_bound
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch08.StageB.p2m810_inf_cycle_path_lower_bound from oversized parent candidate 0333a79a6f9124213d0230382911c08e2b9ae943900f5411ec2aecafadaa4a96.
-- source:
--   candidate-decomposition:89e6ef1b-ec79-406b-ae65-701fa182fc7b:0333a79a6f9124213d0230382911c08e2b9ae943900f5411ec2aecafadaa4a96

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB
theorem p2m810_inf_cycle_path_lower_bound
    (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (q x a : ℝ) (hq : 0 ≤ q) (ha : 0 < a)
    (hx : 0 ≤ x) (hxa : x ≤ a)
    (ε : ℝ) (hε : 0 < ε) (hεa : ε < a) :
    let C := fun (b : ℝ) (ω : Ω) =>
      let u := tauPlus (shifted D.X (x+ε)) (b+ε) ω
      let v := tauMinus (shifted D.X (x+ε)) 0 ω
      let r : ℝ≥0 := match v with
        | ⊤ => 0
        | (s : ℝ≥0) => s
      if u < v then discountedAt q u else
        if v < u then discountedAt q v *
          discountedAt q (reflectedInfExit
            (fun t w => D.X (r+t) w - D.X r w) 0 a ω)
        else 0
    let F := ∫ ω, discountedAt q (reflectedInfExit D.X x a ω) ∂P
    (∫ ω, C a ω ∂P) ≤ F := by sorry
end Kyprianou.Ch08.StageB
