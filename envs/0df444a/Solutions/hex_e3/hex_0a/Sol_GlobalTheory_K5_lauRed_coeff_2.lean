-- Prove2me | solution 2 for GlobalTheory.K5.lauRed_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:56:08.614815+00:00
-- url     : https://prove2.me/submissions/5142ee18-cc37-4d98-a6ee-648a6e3a4898

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_08.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletedLaurentQuotPrimeEquivLaurentFp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5
theorem solution (p : ℕ) [Fact p.Prime] (x : Lau p) (n : ℤ) :
    (lauRed p x).coeff n = PadicInt.toZMod (x.coeff n) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
