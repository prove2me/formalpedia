-- Prove2me | Theorems.hex_3a.hex_e8.Thm_Nikodym_LowerBound_PrivateFamily_lineIdeal_isPrime
-- name    : Nikodym.LowerBound.PrivateFamily.lineIdeal_isPrime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:09:42.962304+00:00
-- url     : https://prove2.me/theorems/3ae89d05-0543-54eb-b973-e086a65784d9
-- title:
--   Private Family: line Ideal is Prime
-- statement:
--   Blueprint F05: the line ideal of the `e`-th line is prime.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L81-L82
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L81-L82

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Theorems.hex_8a.hex_5b.Thm_Nikodym_LowerBound_lineIdeal_isPrime

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
variable [Algebra F K]

theorem Nikodym.LowerBound.PrivateFamily.lineIdeal_isPrime (e : E) : (P.lineIdeal (K := K) e).IsPrime := by sorry
