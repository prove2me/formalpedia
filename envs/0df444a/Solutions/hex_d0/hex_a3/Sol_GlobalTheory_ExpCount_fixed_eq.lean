-- Prove2me | solution 1 for GlobalTheory.ExpCount.fixed_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:09:07.610116+00:00
-- url     : https://prove2.me/submissions/01c5381e-baaa-4b61-80a5-36f9dbd5bd0d

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_34.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardExponentTuplesModEqOneOfPrimeNotDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.ExpCount
namespace GlobalTheory.ExpCount
theorem _root_.solution (l' m : ℕ) (hl : (l' + 1).Prime) (hlm : ¬ (l' + 1) ∣ m)
    (h : ZMod (l' + 1) → ZMod ((l' + 1) * m)) (hfix : ∀ r, h (r - m) + m = h r) (r : ZMod (l' + 1)) :
    h r = h 0 + (((r * (m : ZMod (l' + 1))⁻¹).val * m : ℕ) : ZMod ((l' + 1) * m)) := by
  haveI : Fact (l' + 1).Prime := ⟨hl⟩
  have hm0 : (m : ZMod (l' + 1)) ≠ 0 := fun h0 => hlm ((ZMod.natCast_eq_zero_iff _ _).1 h0)
  have hind : ∀ n : ℕ, h ((n : ZMod (l' + 1)) * m) = h 0 + ((n * m : ℕ) : ZMod ((l' + 1) * m)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hf := hfix (((n + 1 : ℕ) : ZMod (l' + 1)) * m)
      rw [← hf]
      have e : ((n + 1 : ℕ) : ZMod (l' + 1)) * m - m = (n : ZMod (l' + 1)) * m := by push_cast; ring
      rw [e, ih]; push_cast; ring
  have hr : r = (((r * (m : ZMod (l' + 1))⁻¹).val : ℕ) : ZMod (l' + 1)) * m := by
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hm0, mul_one]
  conv_lhs => rw [hr]
  exact hind _
end GlobalTheory.ExpCount
