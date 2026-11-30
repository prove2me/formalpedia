-- Prove2me | solution 1 for LevelStatements.Ln03.isPrimitiveRoot_pow_eq_pow_iff_zmod_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:25:25.870042+00:00
-- url     : https://prove2.me/submissions/811aeff5-53fe-44a3-a964-fde5df28843d

import Mathlib
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LevelStatements LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]
variable {LL : Type*} [Field LL] [CharZero LL]
namespace LevelStatements.Ln03
theorem _root_.solution {N : ℕ} [NeZero N] {ξ : LL} (hξ : IsPrimitiveRoot ξ N) (a b : ℕ) :
    ξ ^ a = ξ ^ b ↔ (a : ZMod N) = b := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hmod : ∀ c : ℕ, ξ ^ c = ξ ^ (c % N) := fun c => by
    conv_lhs => rw [← Nat.div_add_mod c N, pow_add, pow_mul, hξ.pow_eq_one, one_pow, one_mul]
  have hz : (a : ZMod N) = b ↔ a % N = b % N := by
    first
    | exact ZMod.natCast_eq_natCast_iff' a b N
    | (rw [ZMod.natCast_eq_natCast_iff]; rfl)
  rw [hz, hmod a, hmod b]
  exact ⟨fun h => hξ.pow_inj (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) h, fun h => by rw [h]⟩
end LevelStatements.Ln03
