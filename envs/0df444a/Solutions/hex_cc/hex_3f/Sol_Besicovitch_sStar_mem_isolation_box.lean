-- Prove2me | solution 1 for Besicovitch.sStar_mem_isolation_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:22.807161+00:00
-- url     : https://prove2.me/submissions/9d282c06-9d41-49f2-83c7-86c7849e0ba6

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_47.hex_4c.Thm_Besicovitch_certifiedEndpointPair_isEndpointPair
public import Theorems.hex_7d.hex_88.Thm_Besicovitch_IsEndpointPolynomialPair_eq_certifiedEndpointPair
public import Theorems.hex_10.hex_12.Thm_Besicovitch_IsEndpointPair_eq_certifiedEndpointPair
public import Theorems.hex_f5.hex_21.Thm_Besicovitch_sStar_mem_isolation_box_of_unique


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    6933064218259048 / 10 ^ 16 < sStar ∧
      sStar < 6933064218259050 / 10 ^ 16 := by
  apply sStar_mem_isolation_box_of_unique certifiedEndpointPair_isEndpointPair
  intro c B h
  exact congrArg Prod.fst h.eq_certifiedEndpointPair
end Besicovitch
