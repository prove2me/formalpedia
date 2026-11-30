-- Prove2me | solution 1 for GlobalTheory.packetSum_sign_cast_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T05:55:55.129417+00:00
-- url     : https://prove2.me/submissions/2bf7ba4c-6a37-4f23-a09a-8247e7c7f2a9

import Mathlib
import Definitions.hex_3b.hex_fd.Def_Formalism_JacquetSubsetSums_JacquetSubsetSum
import Definitions.hex_bc.hex_5b.Def_Formalism_JacquetSubsetSums_SeparationTR
import Definitions.hex_e6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PacketSumSignCastNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) ≠ 0 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
end GlobalTheory
