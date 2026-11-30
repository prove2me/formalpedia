-- Prove2me | Theorems.hex_0b.hex_01.Thm_Nikodym_LowerBound_minimalPrimes_map_ratFunc
-- name    : Nikodym.LowerBound.minimalPrimes_map_ratFunc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:46:25.975032+00:00
-- url     : https://prove2.me/theorems/0b01a69e-3fb3-4ac5-beec-5fdae7bd8201
-- title:
--   Lower Bound: minimal Primes map rat Func
-- statement:
--   Blueprint TR5: **the minimal primes over `I.map ι` are the extensions of the minimal primes
--   over `I`**, for `ι : P → P'` the base change to `RatFunc K`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Transfer.lean#L70-L81
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Transfer.lean#L70-L81

import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K (RatFunc K)) :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) (RatFunc K))

theorem Nikodym.LowerBound.minimalPrimes_map_ratFunc (I : Ideal (MvPolynomial (Fin d) K)) :
    (I.map ι).minimalPrimes = Ideal.map ι '' I.minimalPrimes := by sorry
