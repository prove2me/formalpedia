-- Prove2me | solution 1 for Besicovitch.SixPointConfiguration.dist_bluePullback
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:55:13.989059+00:00
-- url     : https://prove2.me/submissions/75c993b3-8f82-48e6-a29a-f0d3fd84a886

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
open Besicovitch.SixPointConfiguration
namespace Besicovitch.SixPointConfiguration
theorem _root_.solution (configuration : SixPointConfiguration E)
    (label₁ label₂ : SixPointLabel) :
    dist (configuration.bluePullback label₁) (configuration.bluePullback label₂) =
      dist (configuration .blue label₁) (configuration .blue label₂) := by
  simp only [bluePullback, dist_eq_norm]
  rw [show
    (configuration .blue .root - configuration .blue label₁) -
        (configuration .blue .root - configuration .blue label₂) =
      configuration .blue label₂ - configuration .blue label₁ by abel]
  exact norm_sub_rev _ _
end Besicovitch.SixPointConfiguration
