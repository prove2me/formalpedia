-- Prove2me | Theorems.hex_0c.hex_d1.Thm_DeGiorgi_norm_smoothFunToLp_eq
-- name    : DeGiorgi.norm_smoothFunToLp_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:55:56.953407+00:00
-- url     : https://prove2.me/theorems/0cd118c9-e08b-5dba-999b-8b974e933a52
-- title:
--   De Giorgi: norm smooth Fun To Lp eq
-- statement:
--   Norm of the `L²` class carried by a smooth test function.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L200-L211
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L200-L211

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.norm_smoothFunToLp_eq
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : IsSmoothTestOn Ω u) :
    ‖smoothFunToLp hΩ hu‖ =
      (∫ x, ‖u x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by sorry
