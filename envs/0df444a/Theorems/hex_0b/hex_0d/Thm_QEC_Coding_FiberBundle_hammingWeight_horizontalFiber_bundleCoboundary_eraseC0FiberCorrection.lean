-- Prove2me | Theorems.hex_0b.hex_0d.Thm_QEC_Coding_FiberBundle_hammingWeight_horizontalFiber_bundleCoboundary_eraseC0FiberCorrection
-- name    : QEC.Coding.FiberBundle.hammingWeight_horizontalFiber_bundleCoboundary_eraseC0FiberCorrection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T05:53:32.548195+00:00
-- url     : https://prove2.me/theorems/0b0d8c42-c418-43c8-a36c-8b8d6ecd7b0a
-- title:
--   Fiber Bundle: hamming Weight horizontal Fiber bundle Coboundary erase C0 Fiber Correction
-- statement:
--   Exact Hamming cost of the single-fiber erasure correction over one variable.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/CohomologyDistance.lean#L774-L791
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/CohomologyDistance.lean#L774-L791

import Definitions.hex_3c.hex_14.Def_QEC_Coding_FiberBundle_Distance
import Definitions.hex_2d.hex_fd.Def_QEC_Coding_FiberBundle_RandomBase_Expansion
import Definitions.hex_60.hex_1e.Def_QEC_Coding_FiberBundle_RandomTwist
import Definitions.hex_f5.hex_14.Def_QEC_Coding_FiberBundle_CohomologyDistance
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
universe u

theorem QEC.Coding.FiberBundle.hammingWeight_horizontalFiber_bundleCoboundary_eraseC0FiberCorrection
    {r typeCount ell : Nat}
    [NeZero typeCount] [NeZero ell] [NeZero (ell - 1)]
    (baseSample : RandomBase.Sample r)
    (twistSample : RandomTwist.Sample r typeCount ell)
    (u : Word (ZMod 2)
      (C0Index (Fin (3 * r)) (ZMod (ell * ell))))
    (a : Fin (3 * r)) (b : Fin (4 * r)) :
    HammingWeight
        (horizontalFiber
          (bundleCoboundary
            (RandomTwist.fiberBundleData baseSample twistSample)
            (eraseC0FiberCorrection u a)) b) =
      if baseSample (a, b) then HammingWeight (c0Fiber u a) else 0 := by sorry
