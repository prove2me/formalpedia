-- Prove2me | Theorems.hex_40.hex_0b.Thm_Nikodym_LowerBound_eq_zero_of_dvd_pow_sub_C
-- name    : Nikodym.LowerBound.eq_zero_of_dvd_pow_sub_C
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:40:03.088843+00:00
-- url     : https://prove2.me/theorems/400b2f08-4744-5192-b324-1ff4f152ab13
-- title:
--   Lower Bound: eq zero of dvd pow sub C
-- statement:
--   Blueprint L02: if `(X - a i)^r` divides `f` for pairwise distinct `a i`, and
--   `deg f < r · |s|`, then `f = 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Vanishing.lean#L29-L45
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Vanishing.lean#L29-L45

import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.eq_zero_of_dvd_pow_sub_C {ι : Type*} (s : Finset ι) (a : ι → K) (ha : Set.InjOn a s)
    (r : ℕ) {f : Polynomial K} (hdeg : f.natDegree < r * s.card)
    (hdvd : ∀ i ∈ s, (Polynomial.X - Polynomial.C (a i)) ^ r ∣ f) : f = 0 := by sorry
