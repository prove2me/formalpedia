-- Prove2me | solution 1 for GlobalTheory.exists_length_eq_and_card_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:10:41.006943+00:00
-- url     : https://prove2.me/submissions/cc1bee9e-491e-41b9-ab07-a970f6d59287

import Mathlib
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
import Theorems.hex_34.hex_23.Thm_GlobalTheory_exists_length_eq_and_card_eq_pow_of_isFiniteLength

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution (O : Type) [CommRing O] [IsLocalRing O]
    (M : Type) [AddCommGroup M] [Module O M] [Finite M] :
    ∃ n : ℕ, Module.length O M = n ∧ Nat.card M = Nat.card (IsLocalRing.ResidueField O) ^ n :=
  _root_.GlobalTheory.exists_length_eq_and_card_eq_pow_of_isFiniteLength O M
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
end _root_.GlobalTheory
end GlobalTheory
