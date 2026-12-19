-- Prove2me | Theorems.hex_27.hex_f9.Thm_JwsEd25519Curve_rfcAdd_agrees
-- name    : JwsEd25519Curve.rfcAdd_agrees
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:21:20.628728+00:00
-- url     : https://prove2.me/theorems/27f97539-3b99-508e-8ec4-bdbfa9c7d6e4
-- title:
--   Ed25519: the RFC 8032 extended-coordinate addition formulas compute P + Q
-- statement:
--   For points $P,Q$ on the curve, take their extended coordinates $(x,y,1,xy)$. The RFC's formulas $A=(Y_1-X_1)(Y_2-X_2)$, $B=(Y_1+X_1)(Y_2+X_2)$, $C=T_1\cdot2d\cdot T_2$, $D=Z_1\cdot2\cdot Z_2$, $E=B-A$, $F=D-C$, $G=D+C$, $H=B+A$, $X_3=EF$, $Y_3=GH$, $T_3=EH$, $Z_3=FG$ give $Z_3\neq0$ and $(X_3/Z_3,Y_3/Z_3)$ equals the affine sum. So the formula the RFC recommends is the same law as `add`, and works for every pair of valid points ("They are complete"). Source: RFC 8032 §5.1.4.
-- source:
--   RFC 8032 section 5.1.4

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- The extended-coordinate addition formulas of RFC 8032 section 5.1.4 compute the affine sum, with Z nonzero. -/
theorem rfcAdd_agrees (P Q : Fp × Fp) (hP : OnCurve P) (hQ : OnCurve Q) :
    (rfcAdd (toExt P) (toExt Q)).Z ≠ 0 ∧ toAff (rfcAdd (toExt P) (toExt Q)) = add P Q := by sorry

end JwsEd25519Curve
