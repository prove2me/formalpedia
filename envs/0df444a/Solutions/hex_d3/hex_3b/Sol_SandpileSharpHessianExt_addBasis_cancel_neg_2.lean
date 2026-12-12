-- Prove2me | solution 2 for SandpileSharpHessianExt.addBasis_cancel_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:14:19.297607+00:00
-- url     : https://prove2.me/submissions/e2c6c73e-634d-4dfb-ad80-14925a20fd30

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {d : Nat} (k : Fin d) :
    addBasis (addBasis (zeroVec d) k (-1)) k 1 = zeroVec d := by
  funext m
  simp only [addBasis, zeroVec]
  by_cases h : m = k
  · simp [h]
  · simp [h]
