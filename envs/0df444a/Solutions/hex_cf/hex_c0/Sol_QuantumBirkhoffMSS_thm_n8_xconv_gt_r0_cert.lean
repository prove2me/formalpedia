-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_n8_xconv_gt_r0_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:44:36.284608+00:00
-- url     : https://prove2.me/submissions/e0d78311-ffef-478f-9913-b148f809ef03

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution :
    ((8 : Int) * 3 * 3 - 4 * (8 - 2) * 3 - (8 - 4) < 0) ∧
    0 < evalPolyInt [1, -64, 1568, -18816, 117600, -376320, 564480, -322560, 40320] 24 ∧
    0 < evalPolyInt [8, -448, 9408, -94080, 470400, -1128960, 1128960, -322560] 24 ∧
    0 < evalPolyInt [56, -2688, 47040, -376320, 1411200, -2257920, 1128960] 24 ∧
    0 < evalPolyInt [336, -13440, 188160, -1128960, 2822400, -2257920] 24 ∧
    0 < evalPolyInt [1680, -53760, 564480, -2257920, 2822400] 24 ∧
    0 < evalPolyInt [6720, -161280, 1128960, -2257920] 24 ∧
    0 < evalPolyInt [20160, -322560, 1128960] 24 ∧
    0 < evalPolyInt [40320, -322560] 24 := by
  decide
