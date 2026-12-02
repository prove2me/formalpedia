-- Prove2me | Theorems.hex_31.hex_17.Thm_Besicovitch_SixPointConfiguration_dist_redDisplacement
-- name    : Besicovitch.SixPointConfiguration.dist_redDisplacement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:53:00.717367+00:00
-- url     : https://prove2.me/theorems/3117fb4d-c092-57fb-8351-c175abd8d7f6
-- title:
--   Six Point Configuration: dist red Displacement
-- statement:
--   The distance between red children is their displacement-vector distance.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L61-L65
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L61-L65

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

theorem Besicovitch.SixPointConfiguration.dist_redDisplacement (configuration : SixPointConfiguration E)
    (label₁ label₂ : SixPointLabel) :
    dist (configuration.redDisplacement label₁) (configuration.redDisplacement label₂) =
      dist (configuration .red label₁) (configuration .red label₂) := by sorry
