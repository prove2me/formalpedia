-- Prove2me | solution 2 for SymQStab.Half.Certificate.C2_B4_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:44.725573+00:00
-- url     : https://prove2.me/submissions/f801e4e4-35a6-466c-aaef-5ba8def15cd1

import Definitions.hex_25.hex_06.Def_YuHalf_Cert_Data_C2_B4_Base

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 500000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Cert.Data
theorem solution :
    (evalC2Tree fn3c_B4 ⟨6277101735386680763835789423285057011370805545712025075712, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423286623779233026105122444279808, 0, true⟩ ⟨6277101735386680763835789423208062556914926766152002232646, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408450, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) (.spY (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 1) (.lf 1)))) (.spX (.spZ (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))))) (.spX (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))))) (.spY (.spX (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))))) (.spX (.spZ (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1))) (.spY (.spX (.lf 0) (.lf 1)) (.spX (.lf 0) (.lf 1)))) (.spZ (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1))) (.spY (.spX (.lf 1) (.lf 1)) (.spX (.lf 1) (.lf 1)))))))) = true) := by
  first | rfl | decide
