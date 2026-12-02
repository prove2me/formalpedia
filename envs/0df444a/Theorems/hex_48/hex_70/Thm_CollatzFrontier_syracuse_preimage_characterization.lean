-- Prove2me | Theorems.hex_48.hex_70.Thm_CollatzFrontier_syracuse_preimage_characterization
-- name    : CollatzFrontier.syracuse_preimage_characterization
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:56:21.883567+00:00
-- url     : https://prove2.me/theorems/4870acff-79a7-5856-ba8f-f31ef34f39ce
-- title:
--   Syracuse preimages are exactly (2^v·m − 1)/3 with 2^v·m ≡ 1 mod 3
-- statement:
--   The odd Syracuse preimages of an odd integer m are precisely the numbers (2^v m - 1)/3 where v > 0 and 2^v m ≡ 1 mod 3. Conversely, an odd n has odd image and satisfies the exact equation 2^v·T(n) = 3n+1 for v = v₂(3n+1) > 0. This is a structural characterization of the Collatz/Syracuse preimage tree.
-- source:
--   Derived from Nat.ordProj_mul_ordCompl_eq_self and 2-adic valuation of 3n+1.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- Structural description of the inverse Syracuse tree: for odd `m`, `n` maps to `m` exactly when `n = (2^v*m - 1)/3` for a positive `v` with `2^v*m ≡ 1 (mod 3)`; conversely every odd `n` yields an odd image and the exact factorisation identity. Pure arithmetic, no enumeration. -/
theorem syracuse_preimage_characterization :
    (∀ m v : ℕ, Odd m → 0 < v → (2 ^ v * m) % 3 = 1 →
        Odd ((2 ^ v * m - 1) / 3) ∧ syracuseStep ((2 ^ v * m - 1) / 3) = m) ∧
    (∀ n : ℕ, Odd n →
        Odd (syracuseStep n) ∧ ∃ v : ℕ, 0 < v ∧ 2 ^ v * syracuseStep n = 3 * n + 1) := by sorry
end CollatzFrontier
