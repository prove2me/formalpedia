-- Prove2me | Theorems.hex_0f.hex_89.Thm_Besicovitch_cStar_pos
-- name    : Besicovitch.cStar_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:14:38.249706+00:00
-- url     : https://prove2.me/theorems/0f89cd80-7398-5032-8ac0-785903ef381e
-- title:
--   Besicovitch: c Star pos
-- statement:
--   Twice the six-point endpoint is positive.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L114-L114
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L114-L114

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.cStar_pos : 0 < cStar := by sorry
