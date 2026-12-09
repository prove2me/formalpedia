-- Prove2me | solution 1 for F136SymmetricDesignLeviCore.levi_kirchhoff_factor_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:16:38.276381+00:00
-- url     : https://prove2.me/submissions/40bcc060-71ad-44ed-8097-f53ba96c1bf9

theorem solution (v : Nat) (hv : 3 <= v) :
    1 + (v - 3) + 1 = v - 1 := by omega
