-- Prove2me | Theorems.hex_47.hex_4c.Thm_Besicovitch_certifiedEndpointPair_isEndpointPair
-- name    : Besicovitch.certifiedEndpointPair_isEndpointPair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:11:26.562509+00:00
-- url     : https://prove2.me/theorems/474cdcbf-fb3a-5585-80fb-778bfe2ed92c
-- title:
--   Besicovitch: certified Endpoint Pair is Endpoint Pair
-- statement:
--   The certified polynomial pair is a solution of the natural radical system.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L33-L35
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L33-L35

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.certifiedEndpointPair_isEndpointPair :
    IsEndpointPair certifiedEndpointPair.1 certifiedEndpointPair.2 := by sorry
