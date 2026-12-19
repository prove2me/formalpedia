-- Prove2me | Theorems.hex_0f.hex_bf.Thm_JwsEd25519Curve_decode_encode
-- name    : JwsEd25519Curve.decode_encode
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:21:59.216683+00:00
-- url     : https://prove2.me/theorems/0fbf1ce3-db85-54fa-8b3c-c9561df3c6ae
-- title:
--   Ed25519: point decoding inverts point encoding
-- statement:
--   For every point $P=(x,y)$ on the curve, decoding the 32-octet encoding of $P$ by the algorithm of §5.1.3 (step 1 split, step 2 $u=y^2-1$, $v=dy^2+1$, $x=uv^3(uv^7)^{(p-5)/8}$, step 3 test $vx^2=\pm u$ and multiply by $2^{(p-1)/4}$, step 4 choose the root with parity $x_0$ and reject $x=0$ with $x_0=1$) returns exactly $P$. The proof shows that $uv^3(uv^7)^{(p-5)/8}$ is a square root of $u/v$ up to the factor $2^{(p-1)/4}=\sqrt{-1}$ (Euler's criterion, $2^{(p-1)/2}=-1$), and that the parity bit selects between $x$ and $-x$.
-- source:
--   RFC 8032 section 5.1.3 (https://www.rfc-editor.org/rfc/rfc8032.html#section-5.1.3) and section 5.1.2

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- Decoding the encoding of a curve point returns that point. -/
theorem decode_encode (P : Fp × Fp) (hP : OnCurve P) :
    decodePoint (encode P) = some P := by sorry

end JwsEd25519Curve
