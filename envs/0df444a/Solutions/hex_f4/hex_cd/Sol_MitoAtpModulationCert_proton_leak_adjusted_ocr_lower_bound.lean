-- Prove2me | solution 1 for MitoAtpModulationCert.proton_leak_adjusted_ocr_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:02:02.348713+00:00
-- url     : https://prove2.me/submissions/a1ad1234-5635-4634-b347-6e17eb0d1105

theorem solution (J_coupled J_leak J_total dJ : Int)
    (hSum : J_total = J_coupled + J_leak)
    (hLeak : 4 * J_leak <= J_total)
    (hBoost : 10 * dJ = J_coupled) :
    3 * J_total <= 4 * J_coupled /\
    3 * J_total <= 40 * dJ := by
  omega
