-- Prove2me | Theorems.hex_05.hex_be.Thm_Besicovitch_SixPointConfiguration_norm_rootDisplacement
-- name    : Besicovitch.SixPointConfiguration.norm_rootDisplacement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:54:59.281501+00:00
-- url     : https://prove2.me/theorems/05be4a77-87a3-5bcb-9208-b4bf17e7307e
-- title:
--   Six Point Configuration: norm root Displacement
-- statement:
--   The root displacement of an admissible configuration has unit norm.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L42-L45
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L42-L45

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

theorem Besicovitch.SixPointConfiguration.norm_rootDisplacement {configuration : SixPointConfiguration E} {s : ℝ}
    (h : configuration.IsAdmissibleAt s) : ‖configuration.rootDisplacement‖ = 1 := by sorry
