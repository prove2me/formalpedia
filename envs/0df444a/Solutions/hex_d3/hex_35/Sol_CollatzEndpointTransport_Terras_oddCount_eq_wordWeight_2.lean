-- Prove2me | solution 2 for CollatzEndpointTransport.Terras.oddCount_eq_wordWeight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:00.182688+00:00
-- url     : https://prove2.me/submissions/8d73b3bf-a6f9-4b52-a558-e76a567c0de9

import Mathlib
import Definitions.hex_63.hex_30.Def_CollatzEndpointTransport_Common_TerrasParityBijection
set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.Terras
theorem solution (H n : ℕ) :
    oddCount H n = wordWeight (parityVec H n) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
