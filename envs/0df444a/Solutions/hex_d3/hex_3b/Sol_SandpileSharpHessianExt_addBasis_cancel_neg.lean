-- Prove2me | solution 1 for SandpileSharpHessianExt.addBasis_cancel_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:16:41.757405+00:00
-- url     : https://prove2.me/submissions/49386ee0-bb25-44a7-b35b-1b52e661b4c8

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {d : Nat} (k : Fin d) :
    addBasis (addBasis (zeroVec d) k (-1)) k 1 = zeroVec d := by
  funext m; unfold addBasis zeroVec; by_cases h : m = k <;> simp [h]
