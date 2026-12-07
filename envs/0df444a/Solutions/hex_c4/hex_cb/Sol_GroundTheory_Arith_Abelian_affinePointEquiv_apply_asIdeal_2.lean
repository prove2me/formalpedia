-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.affinePointEquiv_apply_asIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:53:15.020322+00:00
-- url     : https://prove2.me/submissions/f6e2717a-ed71-477e-b2ea-4d8e1585db6b

import Mathlib
import Definitions.hex_4d.hex_31.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FunctionFieldPoint
import Definitions.hex_9b.hex_ae.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Divisors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] (W : WeierstrassCurve F)
variable [IsAlgClosed F]
variable [W.IsElliptic]
theorem solution (p : {xy : F × F // W.toAffine.Nonsingular xy.1 xy.2}) :
    (affinePointEquiv W p).asIdeal = XYIdeal W.toAffine p.1.1 (C p.1.2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
