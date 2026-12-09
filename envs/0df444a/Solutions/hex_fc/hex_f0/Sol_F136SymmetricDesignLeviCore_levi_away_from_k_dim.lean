-- Prove2me | solution 1 for F136SymmetricDesignLeviCore.levi_away_from_k_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:13:20.145946+00:00
-- url     : https://prove2.me/submissions/fd89ade4-5e07-476f-9f55-7046eef7a1f7

theorem solution (v : Nat) (hv : 2 <= v) :
    v + 1 + (v - 2) + 1 = 2 * v := by omega
