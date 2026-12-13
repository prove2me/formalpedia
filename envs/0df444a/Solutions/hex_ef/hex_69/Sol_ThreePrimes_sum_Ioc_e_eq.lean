-- Prove2me | solution 1 for ThreePrimes.sum_Ioc_e_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:56.594728+00:00
-- url     : https://prove2.me/submissions/52eb7744-9abc-4505-b691-11cca4c4a3e2

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

section
open Finset Complex ArithmeticFunction

namespace ThreePrimes

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ofReal_add]
  rw [← Complex.exp_add]
  ring_nf

end ThreePrimes
end

section
open Finset Complex ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

theorem e_eq_eC (x : ℝ) : e x = eC x := by
  simp only [e, eC]
  congr 1
  push_cast
  ring

end ThreePrimes
end

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes
theorem solution (a b : ℕ) (β : ℝ) :
    ∑ n ∈ Ioc a b, e (n * β) = e ((a + 1 : ℕ) * β) * ∑ k ∈ range (b - a), eC (k * β) := by
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range, mul_sum]
  have : b + 1 - (a + 1) = b - a := by omega
  rw [this]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← e_eq_eC, ← e_add]
  congr 1
  push_cast
  ring
