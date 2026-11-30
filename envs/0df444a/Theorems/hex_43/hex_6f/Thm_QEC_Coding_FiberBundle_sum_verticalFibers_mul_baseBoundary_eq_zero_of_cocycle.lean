-- Prove2me | Theorems.hex_43.hex_6f.Thm_QEC_Coding_FiberBundle_sum_verticalFibers_mul_baseBoundary_eq_zero_of_cocycle
-- name    : QEC.Coding.FiberBundle.sum_verticalFibers_mul_baseBoundary_eq_zero_of_cocycle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T06:07:10.469198+00:00
-- url     : https://prove2.me/theorems/436fe281-0626-4f9c-aa43-b7ddfe4b74d3
-- title:
--   Fiber Bundle: sum vertical Fibers mul base Boundary eq zero of cocycle
-- statement:
--   After summing a bundle cocycle equation around the cycle fiber, the horizontal
--   term vanishes and the vertical fiber parities form a base cocycle equation.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/CohomologyRepresentatives.lean#L221-L285
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/CohomologyRepresentatives.lean#L221-L285

import Definitions.hex_f5.hex_14.Def_QEC_Coding_FiberBundle_CohomologyDistance
import Definitions.hex_19.hex_6a.Def_QEC_Coding_FiberBundle_CohomologyRepresentatives
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
universe u

theorem QEC.Coding.FiberBundle.sum_verticalFibers_mul_baseBoundary_eq_zero_of_cocycle
    {r typeCount ell : Nat}
    [NeZero typeCount] [NeZero ell] [NeZero (ell - 1)]
    (baseSample : RandomBase.Sample r)
    (twistSample : RandomTwist.Sample r typeCount ell)
    (z : Word (ZMod 2)
      (QubitIndex (Fin (3 * r)) (Fin (4 * r))
        (ZMod (ell * ell)) (ZMod (ell * ell))))
    (hz :
      z ∈ (chainComplex
        (RandomTwist.fiberBundleData baseSample twistSample)
        ).middleCocycleCode.carrier)
    (b : Fin (4 * r)) :
    (∑ a : Fin (3 * r),
      (∑ j : ZMod (ell * ell), verticalFiber z a j) *
        RandomBase.boundary baseSample a b) = 0 := by sorry
