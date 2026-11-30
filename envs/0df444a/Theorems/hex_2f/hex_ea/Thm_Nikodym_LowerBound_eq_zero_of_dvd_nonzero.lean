-- Prove2me | Theorems.hex_2f.hex_ea.Thm_Nikodym_LowerBound_eq_zero_of_dvd_nonzero
-- name    : Nikodym.LowerBound.eq_zero_of_dvd_nonzero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:39:58.352757+00:00
-- url     : https://prove2.me/theorems/2fea0aac-1a87-52a6-a681-ba17d2c2f7db
-- title:
--   Lower Bound: eq zero of dvd nonzero
-- statement:
--   Blueprint L02: if `(T - ι(a))^r` divides `f` for every nonzero `a ∈ F` and
--   `deg f < r (q - 1)`, then `f = 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Vanishing.lean#L51-L63
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Vanishing.lean#L51-L63

import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]

theorem Nikodym.LowerBound.eq_zero_of_dvd_nonzero {f : Polynomial K} (r : ℕ)
    (hdeg : f.natDegree < r * (Fintype.card F - 1))
    (hdvd : ∀ a : F, a ≠ 0 → (Polynomial.X - Polynomial.C (algebraMap F K a)) ^ r ∣ f) :
    f = 0 := by sorry
