-- Prove2me | solution 2 for Airr_911T00.mul_le_mul_both
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:46:14.458688+00:00
-- url     : https://prove2.me/submissions/6c06c5fd-dcbb-44ad-9c33-2d6584f6f47a

theorem solution {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)
