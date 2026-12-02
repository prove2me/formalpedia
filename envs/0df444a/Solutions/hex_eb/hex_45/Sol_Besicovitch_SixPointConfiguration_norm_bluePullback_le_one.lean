-- Prove2me | solution 1 for Besicovitch.SixPointConfiguration.norm_bluePullback_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:44.961163+00:00
-- url     : https://prove2.me/submissions/ba15abef-e62b-4d3a-a8da-f240a07ad4b4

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
theorem _root_.solution {configuration : SixPointConfiguration E} {s : ℝ}
    (h : configuration.IsAdmissibleAt s) {label : SixPointLabel} (hlabel : label ≠ .root) :
    ‖configuration.bluePullback label‖ ≤ 1 := by
  simpa [bluePullback, dist_eq_norm] using h.child_distance .blue label hlabel
end Besicovitch.SixPointConfiguration
