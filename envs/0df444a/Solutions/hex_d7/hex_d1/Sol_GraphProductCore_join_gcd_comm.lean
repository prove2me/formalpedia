-- Prove2me | solution 1 for GraphProductCore.join_gcd_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:40:50.276532+00:00
-- url     : https://prove2.me/submissions/3c86af53-b1cf-4d15-8485-a4eef1365d49

theorem solution (n m : Nat) :
    Nat.gcd n m = Nat.gcd m n :=
  Nat.gcd_comm n m
