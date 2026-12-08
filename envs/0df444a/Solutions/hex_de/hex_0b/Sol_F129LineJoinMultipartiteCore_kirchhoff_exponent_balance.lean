-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.kirchhoff_exponent_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:45:53.337586+00:00
-- url     : https://prove2.me/submissions/5e762ad7-19fc-4308-a71d-c7f30a697145

theorem solution (n a : Nat) (ha : 2 <= a) (han : a <= n) :
    (a - 2) + (n - a) = n - 2 := by omega
