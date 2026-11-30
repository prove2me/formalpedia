-- Prove2me | solution 1 for GlobalTheory.RamGalDVR.isSeparable_of_isField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:53:50.326942+00:00
-- url     : https://prove2.me/submissions/a45b477c-eb04-4f6f-bd64-eacc249451a2

import Mathlib
import Definitions.hex_99.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationIdxDvdOfGaloisDegreeDvdUnitDvr
import Theorems.hex_ac.hex_62.Thm_P2M_GlobalTheory_RamGalDVR_isSeparable_of_natCast_finrank_ne_zero__891d41baad70

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.RamGalDVR
namespace GlobalTheory.RamGalDVR
theorem _root_.solution {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    [Module.Finite F E] (hF : IsField F) (hE : IsField E)
    (h : (Module.finrank F E : F) ≠ 0) : Algebra.IsSeparable F E := by
  letI := hF.toField
  letI := hE.toField
  exact @isSeparable_of_natCast_finrank_ne_zero' F E _ _ ‹Algebra F E› ‹Module.Finite F E› h
end GlobalTheory.RamGalDVR
