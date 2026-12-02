-- Prove2me | solution 1 for Besicovitch.one_lt_cStar_and_cStar_lt_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:27.090867+00:00
-- url     : https://prove2.me/submissions/da51ff18-81f6-466b-8c0e-4d149d28d9ee

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_85.hex_5b.Thm_Besicovitch_cStar_mem_isolation_box

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution : 1 < cStar ∧ cStar < 2 := by
  rcases cStar_mem_isolation_box with ⟨hl, hu⟩
  constructor <;> norm_num at hl hu ⊢ <;> linarith
end Besicovitch
