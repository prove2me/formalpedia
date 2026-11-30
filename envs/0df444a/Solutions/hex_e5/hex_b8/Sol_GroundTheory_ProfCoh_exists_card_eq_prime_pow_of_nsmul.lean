-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_card_eq_prime_pow_of_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:49:25.123143+00:00
-- url     : https://prove2.me/submissions/171f9489-584f-45f3-b345-bebfa62af1a8

import Mathlib
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Definitions.hex_69.hex_93.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open GroundTheory.LocalField ValuativeRel
namespace GroundTheory.ProfCoh
theorem _root_.solution {A : Type*} [AddCommGroup A] [Finite A] {l : ℕ}
    [Fact l.Prime] (h : ∀ a : A, l • a = 0) : ∃ d, Nat.card A = l ^ d := by
  have hP : IsPGroup l (Multiplicative A) := fun x => ⟨1, by
    rw [pow_one]
    exact congrArg Multiplicative.ofAdd (h (Multiplicative.toAdd x))⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hP
  exact ⟨n, hn⟩
end GroundTheory.ProfCoh
