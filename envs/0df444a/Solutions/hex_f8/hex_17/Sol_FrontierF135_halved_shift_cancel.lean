-- Prove2me | solution 1 for FrontierF135.halved_shift_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:29:09.705197+00:00
-- url     : https://prove2.me/submissions/a2e27186-9fc6-4e99-9157-a89b0e52749c

theorem solution (au av dotuv : Int) :
    (au + av - dotuv) - au - av = -dotuv := by omega
