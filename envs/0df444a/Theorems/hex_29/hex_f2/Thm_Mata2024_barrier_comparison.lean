-- Prove2me | Theorems.hex_29.hex_f2.Thm_Mata2024_barrier_comparison
-- name    : Mata2024.barrier_comparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:14:42.398139+00:00
-- url     : https://prove2.me/theorems/29f2125e-4c68-562a-af33-e3265b6dac7f
-- title:
--   Support: comparison under barrier perturbation
-- statement:
--   Increasing the upper barrier increases the reflected reserve by between zero and the barrier increment. The differences of the lower-barrier minus higher-barrier dividend and injection paths are nondecreasing.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Equations (2.15)–(2.19).

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem barrier_comparison {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (b c x : ℝ) (hb : Eligible M b) (hbc : b < c) :
  let π := barrier M b x;
    let ρ := barrier M c x;
    ∀ᵐ ω ∂P,
      Monotone (fun t => π.L t ω-ρ.L t ω) ∧ Monotone (fun t => π.R t ω-ρ.R t ω) ∧
      ∀ t, reserve M x ρ t ω-reserve M x π t ω ∈ Icc 0 (c-b) := by
  sorry

end Mata2024
