-- Prove2me | solution 1 for Besicovitch.SixPointConfiguration.two_mul_le_dist_redDisplacement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:48.626064+00:00
-- url     : https://prove2.me/submissions/0d6baaaa-d16e-478e-83a3-51ad076ce99c

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Theorems.hex_31.hex_17.Thm_Besicovitch_SixPointConfiguration_dist_redDisplacement

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
open Besicovitch.SixPointConfiguration
namespace Besicovitch.SixPointConfiguration
theorem _root_.solution {configuration : SixPointConfiguration E} {s : ℝ}
    (h : configuration.IsAdmissibleAt s) :
    2 * s ≤ dist (configuration.redDisplacement .left)
      (configuration.redDisplacement .right) := by
  rw [configuration.dist_redDisplacement]
  exact h.sibling_distance .red
end Besicovitch.SixPointConfiguration
