-- Prove2me | Theorems.hex_0f.hex_22.Thm_Nikodym_LowerBound_ringKrullDim_quotient_add_one_of_mem_minimalPrimes_sup
-- name    : Nikodym.LowerBound.ringKrullDim_quotient_add_one_of_mem_minimalPrimes_sup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:29.400479+00:00
-- url     : https://prove2.me/theorems/0f223488-976e-548a-9c66-ca5b140fcca6
-- title:
--   Lower Bound: ring Krull Dim quotient add one of mem minimal Primes sup
-- statement:
--   Blueprint A01 (6): **cutting by a polynomial not in `I` drops the dimension by one.** For
--   `g ∉ I` and `J` a minimal prime over `I + (g)`, `dim (P ⧸ J) + 1 = dim (P ⧸ I)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L349-L362
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L349-L362

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]

theorem Nikodym.LowerBound.ringKrullDim_quotient_add_one_of_mem_minimalPrimes_sup {g : MvPolynomial (Fin d) K}
    (hg : g ∉ I) {J : Ideal (MvPolynomial (Fin d) K)}
    (hJ : J ∈ (I ⊔ Ideal.span {g}).minimalPrimes) :
    ringKrullDim (MvPolynomial (Fin d) K ⧸ J) + 1 = ringKrullDim (MvPolynomial (Fin d) K ⧸ I) := by sorry
