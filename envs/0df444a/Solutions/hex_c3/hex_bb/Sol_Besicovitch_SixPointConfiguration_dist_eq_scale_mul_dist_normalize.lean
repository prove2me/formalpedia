-- Prove2me | solution 1 for Besicovitch.SixPointConfiguration.dist_eq_scale_mul_dist_normalize
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:52:40.176364+00:00
-- url     : https://prove2.me/submissions/10352483-7de8-4dbc-8dab-7d202ecc7d4d

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_61.hex_de.Def_Besicovitch_SixPoint_Normalization
public import Theorems.hex_bd.hex_2b.Thm_Besicovitch_SixPointConfiguration_dist_normalize

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open Besicovitch.SixPointConfiguration
namespace Besicovitch.SixPointConfiguration
theorem _root_.solution (configuration : SixPointConfiguration E)
    (origin : E) {scale : ℝ} (hscale : 0 < scale)
    (color₁ color₂ : SixPointColor) (label₁ label₂ : SixPointLabel) :
    dist (configuration color₁ label₁) (configuration color₂ label₂) =
      scale * dist (configuration.normalize origin scale color₁ label₁)
        (configuration.normalize origin scale color₂ label₂) := by
  rw [configuration.dist_normalize origin hscale]
  field_simp
end Besicovitch.SixPointConfiguration
