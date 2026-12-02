-- Prove2me | Theorems.hex_2b.hex_21.Thm_Besicovitch_SixPointConfiguration_two_mul_le_dist_bluePullback
-- name    : Besicovitch.SixPointConfiguration.two_mul_le_dist_bluePullback
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:26.435999+00:00
-- url     : https://prove2.me/theorems/2b21ae69-b92c-5fc3-89a2-f81717e47ab8
-- title:
--   Six Point Configuration: two mul le dist blue Pullback
-- statement:
--   Admissibility gives the endpoint lower bound for the pulled-back blue pair.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L88-L93
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L88-L93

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

theorem Besicovitch.SixPointConfiguration.two_mul_le_dist_bluePullback {configuration : SixPointConfiguration E} {s : ℝ}
    (h : configuration.IsAdmissibleAt s) :
    2 * s ≤ dist (configuration.bluePullback .left)
      (configuration.bluePullback .right) := by sorry
