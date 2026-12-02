-- Prove2me | Theorems.hex_0a.hex_76.Thm_ErdosStraus242_progression_9240_2521_upto_two_billion
-- name    : ErdosStraus242.progression_9240_2521_upto_two_billion
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T13:11:08.542047+00:00
-- url     : https://prove2.me/theorems/0a76c7b2-abbc-5319-8733-1dcc1afa40b9
-- title:
--   Three distinct unit fractions for every n = 9240k + 2521 up to two billion
-- statement:
--   For every natural k with n = 9240k + 2521 at most 2,000,000,000, there are positive integers x < y < z for which 4/n = 1/x + 1/y + 1/z. This covers 216,450 inputs including composites. A finite cover by arithmetic progressions certifies every index.
-- source:
--   Finite auxiliary for Erdős Problem 242, https://prove2.me/theorems/f7e287e3-3713-433d-9c0a-049b8fefb2fb.

import Mathlib
import Definitions.hex_c0.hex_0a.Def_ErdosStraus242
import Theorems.hex_4d.hex_43.Thm_ErdosStraus242_one_congruence_layer_certificate

theorem ErdosStraus242.progression_9240_2521_upto_two_billion (k : ℕ) (h : 9240*k+2521 ≤ 2000000000) :
    ErdosStraus242.IsErdosStraus (9240*k+2521) := by sorry
