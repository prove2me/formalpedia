-- Prove2me | solution 1 for LefebvreVariations.beal_bases_le_1000_exponents_le_40
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T12:21:23.290935+00:00
-- url     : https://prove2.me/submissions/3854d2bc-686d-47e3-9fbb-13650ae6dfe4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_77.hex_76.Thm_beal_conjecture

theorem solution (a b c x y z : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≤ 1000) (hb1 : b ≤ 1000) (hc1 : c ≤ 1000)
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (hx1 : x ≤ 40) (hy1 : y ≤ 40) (hz1 : z ≤ 40)
    (heq : a ^ x + b ^ y = c ^ z) :
    1 < Nat.gcd (Nat.gcd a b) c :=
  beal_conjecture a b c x y z ha hb hc hx hy hz heq
