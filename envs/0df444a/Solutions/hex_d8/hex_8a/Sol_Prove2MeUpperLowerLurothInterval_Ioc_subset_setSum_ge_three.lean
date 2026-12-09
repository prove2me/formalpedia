-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum_ge_three
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:19:58.84399+00:00
-- url     : https://prove2.me/submissions/985111e6-e0e2-47c1-b08d-23ddedb75c09
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Theorems.hex_21.hex_2e.Thm_Prove2MeUpperLowerLurothInterval_closure_sum_eq_Icc
import Theorems.hex_33.hex_c0.Thm_Prove2MeUpperLowerLurothInterval_Ioc_subset_setSum_of_closure

open Prove2MeUpperLowerLurothInterval

theorem solution (k : ℕ) (hk : 3 ≤ k) :
    Set.Ioc (diameter k) (1 + diameter k) ⊆ setSum (upperDigitSet k) (lowerDigitSet k) := by
  exact Ioc_subset_setSum_of_closure k hk (closure_sum_eq_Icc k hk)
