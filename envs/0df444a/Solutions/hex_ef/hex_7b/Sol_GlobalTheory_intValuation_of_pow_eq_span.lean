-- Prove2me | solution 1 for GlobalTheory.intValuation_of_pow_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:14:04.402167+00:00
-- url     : https://prove2.me/submissions/febf7be1-7c28-4481-976d-15e60d4aac88

import Mathlib
import Definitions.hex_0d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrescribedValuationDifferenceElements
import Theorems.hex_e7.hex_ac.Thm_GlobalTheory_ne_zero_of_pow_eq_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain WithZero
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {A : Type} [CommRing A] [IsDedekindDomain A]
    (v : HeightOneSpectrum A) (P : Ideal A) [hPp : P.IsPrime] (hP : P ≠ ⊥) (k : ℕ) (x : A)
    (hx : P ^ k = Ideal.span {x}) :
    v.intValuation x = if v.asIdeal = P then exp (-(k : ℤ)) else 1 := by
  have hx0 := ne_zero_of_pow_eq_span P hP k x hx
  rw [v.intValuation_eq_exp_neg_multiplicity hx0, ← hx]
  split_ifs with h
  · subst h
    rw [multiplicity_pow_self_of_prime v.prime]
  · have : multiplicity v.asIdeal (P ^ k) = 0 := by
      rw [multiplicity_eq_zero]
      intro hd
      have hle : P ^ k ≤ v.asIdeal := Ideal.le_of_dvd hd
      have hPv : P ≤ v.asIdeal := v.isPrime.le_of_pow_le hle
      exact h ((hPp.isMaximal hP).eq_of_le v.isPrime.ne_top hPv).symm
    rw [this]; simp
end GlobalTheory
