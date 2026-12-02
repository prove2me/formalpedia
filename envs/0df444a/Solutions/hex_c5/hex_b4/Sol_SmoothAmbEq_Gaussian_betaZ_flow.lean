-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.betaZ_flow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:19:18.538481+00:00
-- url     : https://prove2.me/submissions/f4964a50-5727-49ac-afda-4e91d64469ac

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

open SmoothAmbEq.Gaussian

theorem solution (M : Model) {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (z β : ℝ) {t₀ t : ℝ}
    (ht : 0 ≤ t) (s : ℝ) (ω : Ω) :
    betaZ M W z t (betaZ M W z t₀ β t ω) s ω = betaZ M W z t₀ β s ω := by
  have hσ := M.hσ; have hσ₀ := M.hσ₀
  have hζ : M.ζ t ≠ 0 := by unfold Model.ζ; positivity
  unfold betaZ
  field_simp
  ring

