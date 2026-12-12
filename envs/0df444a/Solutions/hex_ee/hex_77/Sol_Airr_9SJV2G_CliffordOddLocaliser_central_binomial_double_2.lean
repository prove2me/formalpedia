-- Prove2me | solution 2 for Airr_9SJV2G.CliffordOddLocaliser.central_binomial_double
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:41:12.206999+00:00
-- url     : https://prove2.me/submissions/9a8a48e5-5fdc-411c-9da5-984a8fe95ba8

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G
import Theorems.hex_17.hex_be.Thm_Airr_9SJV2G_CliffordOddLocaliser_binom_symm

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution (r : Nat) (hr : r ≥ 1) :
    binom (2 * r) r = 2 * binom (2 * r - 1) (r - 1) := by
  cases r with
  | zero => omega
  | succ m =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have h3 : (m + 1) - 1 = m := by omega
    rw [h2, h3, h1]
    change binom (2 * m + 1) m + binom (2 * m + 1) (m + 1) = 2 * binom (2 * m + 1) m
    have hsym : binom (2 * m + 1) (m + 1) = binom (2 * m + 1) m := by
      have := binom_symm (2 * m + 1) m (by omega)
      have heq : 2 * m + 1 - m = m + 1 := by omega
      rw [heq] at this
      exact this
    rw [hsym]
    omega
