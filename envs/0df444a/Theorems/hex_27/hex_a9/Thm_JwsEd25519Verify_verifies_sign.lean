-- Prove2me | Theorems.hex_27.hex_a9.Thm_JwsEd25519Verify_verifies_sign
-- name    : JwsEd25519Verify.verifies_sign
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:20:14.073514+00:00
-- url     : https://prove2.me/theorems/27a9a5bc-bcdc-5925-8913-71a0af925650
-- title:
--   Ed25519: honest signatures satisfy [8][S]B = [8]R + [8][k]A
-- statement:
--   Same as `verifiesStrict_sign` for the cofactored equation $[8][S]B=[8]R+[8][k]A$ of RFC 8032 §5.1.7. This is the completeness (correctness) of Ed25519 verification, for any hash function $H$.
-- source:
--   RFC 8032 section 5.1.7 (https://www.rfc-editor.org/rfc/rfc8032.html#section-5.1.7) step 3

import Mathlib
import Definitions.hex_b3.hex_2b.Def_JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

/-- A signature made by `sign` satisfies the cofactored verification equation. -/
theorem verifies_sign (H : List Byte → ℕ) (s r : ℕ) (M : List Byte) :
    Verifies H (encode (smul s B)) M (sign H s r M) := by sorry

end JwsEd25519Verify
