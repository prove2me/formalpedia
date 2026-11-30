-- Prove2me | Theorems.hex_17.hex_ef.Thm_Nikodym_LowerBound_primeSpectrum_comap_strictMono_of_isIntegral
-- name    : Nikodym.LowerBound.primeSpectrum_comap_strictMono_of_isIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:43.550472+00:00
-- url     : https://prove2.me/theorems/17ef705f-b2ba-56ec-8202-4211e38ebd54
-- title:
--   Lower Bound: prime Spectrum comap strict Mono of is Integral
-- statement:
--   Blueprint A01 (1): `comap` along an integral extension is strictly monotone on primes.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L43-L47
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L43-L47

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem Nikodym.LowerBound.primeSpectrum_comap_strictMono_of_isIntegral [Algebra.IsIntegral R S] :
    StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by sorry
