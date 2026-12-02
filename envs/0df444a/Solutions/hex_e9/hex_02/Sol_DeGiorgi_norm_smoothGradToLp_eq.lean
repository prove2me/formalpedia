-- Prove2me | solution 1 for DeGiorgi.norm_smoothGradToLp_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:58:49.635332+00:00
-- url     : https://prove2.me/submissions/8d14b1e3-e19a-491a-9785-5198441f61c4

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Theorems.hex_c2.hex_9e.Thm_DeGiorgi_norm_gradLpOfWitness_eq

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : IsSmoothTestOn Ω u) :
    ‖smoothGradToLp hΩ hu‖ =
      (∫ x, ‖smoothGradField u x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by
  exact norm_gradLpOfWitness_eq (smoothTestWitness hΩ hu)
end DeGiorgi
