-- Prove2me | solution 1 for Airr_9X9R25.four_d_plus_4_lt_4pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:30:07.132264+00:00
-- url     : https://prove2.me/submissions/435c0ab1-1a8a-4d38-a593-e5da8bccde36

theorem solution (d : Nat) (hd : 2 ≤ d) : 4 * d + 4 < 2 ^ d * 4 := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · have h1 : 4 * k + 4 < 2 ^ k * 4 := ih hk
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    · have hk1 : k = 1 := by omega
      subst hk1
      decide
