-- Prove2me | solution 1 for Besicovitch.sStar_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:21:08.937492+00:00
-- url     : https://prove2.me/submissions/b9e32dd2-cd73-49c5-9e1a-5663cf4e53ef

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_16.hex_2d.Thm_Besicovitch_half_lt_sStar_and_sStar_lt_one_certified

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution : sStar < 1 :=
  half_lt_sStar_and_sStar_lt_one_certified.2
end Besicovitch
