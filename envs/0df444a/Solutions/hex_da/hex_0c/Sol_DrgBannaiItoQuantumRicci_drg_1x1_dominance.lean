-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.drg_1x1_dominance
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:02:14.630136+00:00
-- url     : https://prove2.me/submissions/924a9668-fe7c-4e71-bf74-bb416d06bfa8


theorem solution (v k a1 : Int) (hv : v ≥ 4) (hk : k ≥ 2) :
    (a1 * v + 4) < (2 * k + a1) * v := by
  have h1 : 2 * 4 ≤ k * v := Int.mul_le_mul hk hv (by decide) (by omega)
  have e : (2 * k + a1) * v = 2 * (k * v) + a1 * v := by grind
  omega
