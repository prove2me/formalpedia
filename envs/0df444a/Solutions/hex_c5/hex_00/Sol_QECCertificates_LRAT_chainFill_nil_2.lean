-- Prove2me | solution 2 for QECCertificates.LRAT.chainFill_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:12.303586+00:00
-- url     : https://prove2.me/submissions/75339144-5a47-4342-a8d2-4635de16dbea

module
public import Definitions.hex_1f.hex_1b.Def_LeanPool_QECCertificates_Reflect_Encode
public import Definitions.hex_ac.hex_91.Def_LeanPool_QECCertificates_Reflect_Complete
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates QECCertificates.LRAT
theorem solution (σ : Assign) (acc : Bool) (c t : Nat) :
    chainFill σ [] acc c t = false := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
