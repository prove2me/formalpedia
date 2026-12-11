-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_n6_xconv_gt_r0_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:43:23.062845+00:00
-- url     : https://prove2.me/submissions/d2b4ced5-49b4-419f-ade8-480d8d0ca3ce

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution :
    let u : Int × Int := (8, 2)
    isPosZSqrt 19 (evalPolyZSqrt 19 [1, -36, 450, -2400, 5400, -4320, 720] u) = true ∧
    isPosZSqrt 19 (evalPolyZSqrt 19 [6, -180, 1800, -7200, 10800, -4320] u) = true ∧
    isPosZSqrt 19 (evalPolyZSqrt 19 [30, -720, 5400, -14400, 10800] u) = true ∧
    isPosZSqrt 19 (evalPolyZSqrt 19 [120, -2160, 10800, -14400] u) = true ∧
    isPosZSqrt 19 (evalPolyZSqrt 19 [360, -4320, 10800] u) = true ∧
    isPosZSqrt 19 (evalPolyZSqrt 19 [720, -4320] u) = true := by
  decide
