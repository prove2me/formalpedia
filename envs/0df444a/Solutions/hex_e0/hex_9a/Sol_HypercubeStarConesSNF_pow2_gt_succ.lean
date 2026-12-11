-- Prove2me | solution 1 for HypercubeStarConesSNF.pow2_gt_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:18:03.459895+00:00
-- url     : https://prove2.me/submissions/ac1195fa-e507-48f8-acc7-2becdff05fed

theorem solution (d : Nat) (hd : 2 ≤ d) : d + 1 < 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    if hk : 2 ≤ k then
      have h1 : k + 1 < 2 ^ k := ih hk
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    else
      have hk1 : k = 1 := by omega
      subst hk1
      decide
