-- Prove2me | solution 2 for F129LineJoinMultipartiteCore.kirchhoff_exponent_balance
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:16:55.59702+00:00
-- url     : https://prove2.me/submissions/b9afdcae-ea20-424f-872f-abe7ed9a16fd

theorem solution (n a : Nat) (ha : 2 <= a) (han : a <= n) :
    (a - 2) + (n - a) = n - 2 := by
  omega
