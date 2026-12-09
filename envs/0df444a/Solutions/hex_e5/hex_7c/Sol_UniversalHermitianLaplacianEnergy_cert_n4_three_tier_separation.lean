-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.cert_n4_three_tier_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:53:03.827603+00:00
-- url     : https://prove2.me/submissions/01cfee05-a0b4-4812-b8ef-9a8f79de5d33

theorem solution :
    -- 6 < 2 + 2 sqrt(5) <=> 4 < 2 sqrt(5) <=> 16 < 20
    (16 < 20) ∧
    -- 2 + 2 sqrt(5) < 4 sqrt(3) <=> 1 + sqrt(5) < 2 sqrt(3) <=> 6 + 2 sqrt(5) < 12 <=> 2 sqrt(5) < 6 <=> 20 < 36
    (20 < 36) ∧
    -- 5-decimal window for 2 + 2 sqrt(5) ~ 6.47214: (4472135)^2 < 20 * (10^6)^2 < (4472145)^2
    ((4472135 : Nat) ^ 2 < 20 * 1000000 ^ 2 ∧ 20 * 1000000 ^ 2 < (4472145 : Nat) ^ 2) ∧
    -- 5-decimal window for 4 sqrt(3) ~ 6.92820: (6928195)^2 < 48 * (10^6)^2 < (6928205)^2
    ((6928195 : Nat) ^ 2 < 48 * 1000000 ^ 2 ∧ 48 * 1000000 ^ 2 < (6928205 : Nat) ^ 2) := by
  decide
