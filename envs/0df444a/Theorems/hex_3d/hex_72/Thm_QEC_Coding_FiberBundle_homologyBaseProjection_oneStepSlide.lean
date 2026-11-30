-- Prove2me | Theorems.hex_3d.hex_72.Thm_QEC_Coding_FiberBundle_homologyBaseProjection_oneStepSlide
-- name    : QEC.Coding.FiberBundle.homologyBaseProjection_oneStepSlide
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T07:10:39.677179+00:00
-- url     : https://prove2.me/theorems/3d728d73-98bc-49c8-a365-ecabc8b0f20a
-- title:
--   Fiber Bundle: homology Base Projection one Step Slide
-- statement:
--   A sliding step does not change the bundle-to-base homology projection.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/HomologyRepresentatives.lean#L3651-L3666
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/HomologyRepresentatives.lean#L3651-L3666

import Definitions.hex_19.hex_6a.Def_QEC_Coding_FiberBundle_CohomologyRepresentatives
import Definitions.hex_6e.hex_cf.Def_QEC_Coding_FiberBundle_TwistGraph
import Definitions.hex_d5.hex_2d.Def_QEC_Coding_FiberBundle_HomologyRepresentatives
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
universe u

theorem QEC.Coding.FiberBundle.homologyBaseProjection_oneStepSlide
    {r typeCount ell : Nat}
    [NeZero typeCount] [NeZero ell] [NeZero (ell - 1)]
    (baseSample : RandomBase.Sample r)
    (twistSample : RandomTwist.Sample r typeCount ell)
    (z : Word (ZMod 2)
      (QubitIndex (Fin (3 * r)) (Fin (4 * r))
        (ZMod (ell * ell)) (ZMod (ell * ell))))
    (h : Word (ZMod 2)
      (Fin (4 * r) × ZMod (ell * ell))) :
    homologyBaseProjection
        (oneStepSlide baseSample twistSample z h) =
      homologyBaseProjection z := by sorry
