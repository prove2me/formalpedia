-- Prove2me | solution 1 for F137IGraphCompanionCore.palindromic_symbol_degree
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:13:17.89992+00:00
-- url     : https://prove2.me/submissions/01168196-7212-4f35-be5a-9e3aed652e68

theorem solution (j k : Nat) :
    (j + k) + (j + k) = 2 * (j + k) := by omega
