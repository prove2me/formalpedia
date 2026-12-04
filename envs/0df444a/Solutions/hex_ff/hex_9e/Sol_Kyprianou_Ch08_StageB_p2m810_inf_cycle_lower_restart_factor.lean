-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_inf_cycle_lower_restart_factor
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T16:34:31.38848+00:00
-- url     : https://prove2.me/submissions/a1599ffc-da54-4cb9-b511-b9ac5645f248
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_14.hex_f8.Thm_Kyprianou_Ch08_StageB_p2m810_lower_restart_finite_truncation
import Theorems.hex_80.hex_5e.Thm_Kyprianou_Ch08_StageB_p2m810_lower_restart_from_truncations
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution :
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
      (W : ℝ → ℝ → ℝ),
      IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
      HasSourceScaleFamily ψ W →
      ∀ (q x a : ℝ), 0 ≤ q → 0 < a → 0 ≤ x → x ≤ a →
      ∀ ε b : ℝ, 0 < ε → 0 < b → x ≤ b →
      let lower := fun ω =>
        let u := tauPlus (shifted D.X (x+ε)) (b+ε) ω
        let v := tauMinus (shifted D.X (x+ε)) 0 ω
        let r : ℝ≥0 := match v with
          | ⊤ => 0
          | (s : ℝ≥0) => s
        if v < u then
          discountedAt q v *
            discountedAt q (reflectedInfExit
              (fun t w => D.X (r+t) w - D.X r w) 0 a ω)
        else 0
      Integrable lower P ∧
      (∫ ω, lower ω ∂P) =
        downBeforeUpExpectation P D.X q (x+ε) (b+ε) *
          (∫ ω, discountedAt q (reflectedInfExit D.X 0 a ω) ∂P) := by
  intro Ω mΩ P hP D ψ W hψ hW q x a hq ha hx hxa ε b hε hb hxb
  exact p2m810_lower_restart_from_truncations Ω P D q x a ε b
    hq ha hx hxa hε hb hxb
    (fun n => p2m810_lower_restart_finite_truncation
      Ω P D q x a ε b n hq ha hx hxa hε hb hxb)
