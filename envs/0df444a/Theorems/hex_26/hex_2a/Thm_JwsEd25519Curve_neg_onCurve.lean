-- Prove2me | Theorems.hex_26.hex_2a.Thm_JwsEd25519Curve_neg_onCurve
-- name    : JwsEd25519Curve.neg_onCurve
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:19:17.276309+00:00
-- url     : https://prove2.me/theorems/262a7705-7096-574a-ab18-d5b17efdfcd6
-- title:
--   Ed25519: the negative of a point is on the curve
-- statement:
--   If $(x,y)$ is on the curve then $(-x,y)$ is, since the equation only involves $x^2$.
-- source:
--   RFC 8032 section 5.1.4

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- The negative (-x, y) of a curve point is a curve point. -/
theorem neg_onCurve (P : Fp × Fp) (hP : OnCurve P) :
    OnCurve (neg P) := by sorry

end JwsEd25519Curve
