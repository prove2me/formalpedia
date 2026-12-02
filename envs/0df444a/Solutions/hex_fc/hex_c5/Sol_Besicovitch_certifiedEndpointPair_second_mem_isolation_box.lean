-- Prove2me | solution 1 for Besicovitch.certifiedEndpointPair_second_mem_isolation_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:21:01.564151+00:00
-- url     : https://prove2.me/submissions/e0853326-2885-4c8f-945e-a4448e547f72

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_47.hex_4c.Thm_Besicovitch_certifiedEndpointPair_isEndpointPair
public import Theorems.hex_81.hex_ea.Thm_Besicovitch_IsEndpointPair_second_mem_isolation_box


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    2873744161801659 / 10 ^ 15 < certifiedEndpointPair.2 ∧
      certifiedEndpointPair.2 < 2873744161801662 / 10 ^ 15 :=
  certifiedEndpointPair_isEndpointPair.second_mem_isolation_box
end Besicovitch
