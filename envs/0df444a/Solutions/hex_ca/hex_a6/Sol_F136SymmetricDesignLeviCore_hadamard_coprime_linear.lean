-- Prove2me | solution 1 for F136SymmetricDesignLeviCore.hadamard_coprime_linear
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:14:50.338652+00:00
-- url     : https://prove2.me/submissions/f2f9bc01-4ab0-4cbb-8fa4-7881ed1f4b55

theorem solution (t : Int) :
    2 * ((2 * t - 1) - (t - 1)) - (2 * t - 1) = 1 := by omega
