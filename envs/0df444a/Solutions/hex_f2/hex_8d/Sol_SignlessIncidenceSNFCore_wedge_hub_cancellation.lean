-- Prove2me | solution 1 for SignlessIncidenceSNFCore.wedge_hub_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:06:06.167819+00:00
-- url     : https://prove2.me/submissions/dbd2a725-80e8-4ac9-a962-a809eed15f05

theorem solution (b S : Int) :
    (4 * b - S) - 2 * (2 * b - S) + (-S) = 0 := by omega
