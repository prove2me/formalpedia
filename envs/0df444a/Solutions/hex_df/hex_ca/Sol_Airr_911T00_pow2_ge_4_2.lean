-- Prove2me | solution 2 for Airr_911T00.pow2_ge_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:45:34.494039+00:00
-- url     : https://prove2.me/submissions/6ad15d85-3b68-4744-8f93-02ad2c2bea0c

theorem solution (d : Nat) (hd : 2 ≤ d) : 4 ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · have h1 : 4 ≤ 2 ^ k := ih hk
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    · have hk1 : k = 1 := by omega
      subst hk1
      decide
