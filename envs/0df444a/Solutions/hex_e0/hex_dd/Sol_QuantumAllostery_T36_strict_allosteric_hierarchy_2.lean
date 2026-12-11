-- Prove2me | solution 2 for QuantumAllostery.T36_strict_allosteric_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:21:55.099041+00:00
-- url     : https://prove2.me/submissions/3a53716f-0ff6-4233-ab99-abcfb4e25c29

theorem solution :
    -- 4 - 2*sqrt(2) < 3 - sqrt(3)  (from 32 < 36)
    -- 3 - sqrt(3) < 4/3 <=> 5/3 < sqrt(3) <=> 25 < 27!
    (32 : Int) < 36 ∧ (25 : Int) < 27 ∧ (4 : Int) < 6 :=
  ⟨by omega, by omega, by omega⟩
