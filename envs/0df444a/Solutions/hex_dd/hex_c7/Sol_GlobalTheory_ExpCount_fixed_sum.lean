-- Prove2me | solution 1 for GlobalTheory.ExpCount.fixed_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:20:34.274862+00:00
-- url     : https://prove2.me/submissions/265f4f11-0108-4366-8193-eddabf9ef322

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_34.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardExponentTuplesModEqOneOfPrimeNotDvd
import Theorems.hex_1f.hex_33.Thm_GlobalTheory_ExpCount_pow_val_add_natCast
import Theorems.hex_d0.hex_a3.Thm_GlobalTheory_ExpCount_fixed_eq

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
theorem _root_.solution (M l' m : ℕ) (Q : ZMod M) (hl : (l' + 1).Prime) (hlm : ¬ (l' + 1) ∣ m) (hm : 0 < m)
    (hQ : Q ^ ((l' + 1) * m) = 1)
    (h : ZMod (l' + 1) → ZMod ((l' + 1) * m)) (hfix : ∀ r, h (r - m) + m = h r) :
    ∑ r, Q ^ (h r).val = Q ^ (h 0).val * ∑ i ∈ Finset.range (l' + 1), Q ^ (m * i) := by
  haveI : Fact (l' + 1).Prime := ⟨hl⟩
  haveI : NeZero ((l' + 1) * m) := ⟨by positivity⟩
  have hm0 : (m : ZMod (l' + 1)) ≠ 0 := fun h0 => hlm ((ZMod.natCast_eq_zero_iff _ _).1 h0)
  rw [Finset.sum_congr rfl (fun r _ => by rw [fixed_eq l' m hl hlm h hfix r, pow_val_add_natCast Q hQ]),
    ← Finset.mul_sum]
  congr 1
  have e1 : ∑ r : ZMod (l' + 1), Q ^ ((r * (m : ZMod (l' + 1))⁻¹).val * m)
      = ∑ s : ZMod (l' + 1), Q ^ (s.val * m) :=
    Equiv.sum_comp (Equiv.mulRight₀ ((m : ZMod (l' + 1))⁻¹) (inv_ne_zero hm0)) (fun s : ZMod (l' + 1) => Q ^ (s.val * m))
  rw [e1, ← Fin.sum_univ_eq_sum_range (fun i => Q ^ (m * i)) (l' + 1)]
  exact Finset.sum_congr rfl fun s _ => by rw [mul_comm]; rfl
end GlobalTheory.ExpCount
