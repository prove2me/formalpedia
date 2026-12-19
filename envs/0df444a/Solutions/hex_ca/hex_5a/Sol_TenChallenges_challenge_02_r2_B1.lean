-- Prove2me | solution 1 for TenChallenges.challenge_02_r2_B1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T15:40:18.252699+00:00
-- url     : https://prove2.me/submissions/35edc834-aa05-4cef-a1ea-eb9aa7870887
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d3.hex_f5.Thm_TenChallenges_excl_minors_GF2
import Definitions.hex_48.hex_6b.Def_TenChallenges_Challenge_02
set_option autoImplicit false
open TenChallenges

theorem solution : statement_02 2 1 := by
  intro p m hp hm hle
  have h2 : 2 ≤ p := hp.out.two_le
  have hm1 : m = 1 := by
    by_contra hcon
    have h2m : 2 ≤ m := by omega
    have : 2 ^ 2 ≤ p ^ m := (Nat.pow_le_pow_left h2 2).trans (Nat.pow_le_pow_right (by omega) h2m)
    omega
  subst hm1
  have hp2 : p = 2 := by simp at hle; omega
  subst hp2
  exact @excl_minors_GF2 hp
