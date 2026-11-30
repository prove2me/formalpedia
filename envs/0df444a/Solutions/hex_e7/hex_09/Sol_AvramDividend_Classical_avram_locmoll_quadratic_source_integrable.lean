-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_quadratic_source_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:35:17.987215+00:00
-- url     : https://prove2.me/submissions/7a20d008-eb12-45c0-9804-b685d5fcc607

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (t : ℝ≥0) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Integrable (fun ω => Real.exp (ρ * X.X t ω) *
      (Real.exp (X.X t ω) - 1)^2) P := by
  have h0 := (X.laplace t ρ hρ).1
  have h1 := (X.laplace t (ρ+1) (by linarith)).1
  have h2 := (X.laplace t (ρ+2) (by linarith)).1
  have hs := (h2.sub (h1.const_mul 2)).add h0
  refine hs.congr (Filter.Eventually.of_forall fun ω => ?_)
  change Real.exp ((ρ+2)*X.X t ω)-2*Real.exp ((ρ+1)*X.X t ω)+Real.exp (ρ*X.X t ω) = _
  rw [show (ρ+2)*X.X t ω = ρ*X.X t ω+(X.X t ω+X.X t ω) by ring,
    Real.exp_add,Real.exp_add,show (ρ+1)*X.X t ω = ρ*X.X t ω+X.X t ω by ring,Real.exp_add]
  ring
