-- Prove2me | solution 1 for Nikodym.LowerBound.exists_minimalPrimes_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:03:44.517418+00:00
-- url     : https://prove2.me/submissions/68bd4d77-bb64-4535-b4d0-8b15102d7a56

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
omit [I.IsPrime]
namespace Nikodym.LowerBound
theorem _root_.solution {Q : Ideal (MvPolynomial (Fin d) K)} [Q.IsPrime] (h : I ≤ Q) :
    ∃ p ∈ I.minimalPrimes, p ≤ Q :=
  Ideal.exists_minimalPrimes_le h
end Nikodym.LowerBound
