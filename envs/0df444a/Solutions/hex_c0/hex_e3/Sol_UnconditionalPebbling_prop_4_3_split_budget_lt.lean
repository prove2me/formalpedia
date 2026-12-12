-- Prove2me | solution 1 for UnconditionalPebbling.prop_4_3_split_budget_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:02:24.57683+00:00
-- url     : https://prove2.me/submissions/691ed09e-6423-42f8-b983-22094963756c

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem solution (b c_h c_h' tot s_K s_I : Nat)
    (htot : 3 * b + 1 ≤ tot) (hsI : s_I ≤ b) (hlt : s_K < s_I)
    (hacc : 2 * c_h' = tot + c_h - s_K - s_I) :
    (s_I - s_K) + 1 ≤ c_h' := by
  omega
