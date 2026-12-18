-- Prove2me | Theorems.hex_1a.hex_75.Thm_JwsEddsa_sign_equation_cofactored
-- name    : JwsEddsa.sign_equation_cofactored
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T20:22:45.899016+00:00
-- url     : https://prove2.me/theorems/1a75f7ef-0773-5ffb-af18-158526c24b35
-- title:
--   EdDSA verification equation (cofactored) holds for honest scalars
-- statement:
--   **The EdDSA verification equation, cofactored form.** With $G,B,L,r,k,s$ and $L\cdot B=0$ as in the cofactorless statement, and any natural number $c$ (Ed448 has $c=4$), the scalar $S=(r+ks)\bmod L$ satisfies
--   $$[c]\big([S]B\big) \;=\; [c]\big([r]B\big) + [c]\big([k]([s]B)\big),$$
--   that is, $[c][S]B=[c]R+[c][k]A$, the check in RFC 8032 sections 3.4 and 5.2.7 step 3 (first form). It is the cofactorless equation multiplied by $c$; for $c=0$ it is trivial. Abstract group only: nothing about Ed448 arithmetic, hashing, encodings or implementations.
-- source:
--   RFC 8032 (Josefsson, Liusvaara, Jan 2017), https://www.rfc-editor.org/rfc/rfc8032.html, sections 3.3, 3.4, 5.2.6, 5.2.7

import Mathlib
import Definitions.hex_a6.hex_d8.Def_JwsEddsa

namespace JwsEddsa

/-- RFC 8032 section 3.4 and 5.2.7: for every cofactor `c` (Ed448 has `c = 4`), the
cofactored equation `[c][S]B = [c]R + [c][k]A` holds for `S = (r + k * s) mod L`, `R = [r]B`,
`A = [s]B`, `L • B = 0`. -/
theorem sign_equation_cofactored {G : Type} [AddCommGroup G] (B : G) (L r k s : ℕ)
    (hLB : L • B = 0) (c : ℕ) :
    c • (scalarS L r k s • B) = c • (r • B) + c • (k • (s • B)) := by sorry

end JwsEddsa
