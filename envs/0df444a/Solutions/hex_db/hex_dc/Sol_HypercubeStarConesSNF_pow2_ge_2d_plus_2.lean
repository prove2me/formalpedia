-- Prove2me | solution 1 for HypercubeStarConesSNF.pow2_ge_2d_plus_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:18:20.047027+00:00
-- url     : https://prove2.me/submissions/7b0f1c9a-0daa-4303-8667-e6a8aac53569

theorem solution (d : Nat) (hd : 3 ≤ d) : 2 * d + 2 ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    if hk : 3 ≤ k then
      have h1 : 2 * k + 2 ≤ 2 ^ k := ih hk
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    else
      have hk2 : k = 2 := by omega
      subst hk2
      decide
