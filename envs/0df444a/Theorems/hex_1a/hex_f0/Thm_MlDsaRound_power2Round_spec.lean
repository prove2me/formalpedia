-- Prove2me | Theorems.hex_1a.hex_f0.Thm_MlDsaRound_power2Round_spec
-- name    : MlDsaRound.power2Round_spec
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T23:55:34.38501+00:00
-- url     : https://prove2.me/theorems/1af0abfd-af34-5ecb-8a9a-1a7f775d0adc
-- title:
--   Power2Round recomposes r mod q with a centered low part
-- statement:
--   **Power2Round splits $r\bmod q$ exactly.** For $q>0$, $d>0$ and any integer $r$, writing $(r_1,r_0)=\mathrm{Power2Round}(r)$: $r_1\cdot2^d+r_0=r\bmod q$ and $-2^{d-1}<r_0\le2^{d-1}$. This is the statement of Algorithm 35 and Section 7.4 that $r\equiv r_1 2^d+r_0\pmod q$ with a centered low part; it holds as an equality of integers because $r_1$ is defined with an exact division. The hypothesis $q>0$ is a convention (a modulus) and is not needed for the proof. Limits: single coefficients only.
-- source:
--   NIST FIPS 204 Section 7.4 (https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf), Algorithm 35

import Mathlib
import Definitions.hex_82.hex_ea.Def_MlDsaRound

namespace MlDsaRound

/-- FIPS 204 Algorithm 35: for `q > 0` and `d > 0`, `Power2Round` splits `r mod q` exactly as
`r1 * 2^d + r0` with `-2^(d-1) < r0 ≤ 2^(d-1)`. -/
theorem power2Round_spec (q d : ℕ) (hq : 0 < q) (hd : 0 < d) (r : ℤ) :
    (power2Round q d r).1 * 2 ^ d + (power2Round q d r).2 = r % (q : ℤ) ∧
    -(2 : ℤ) ^ (d - 1) < (power2Round q d r).2 ∧ (power2Round q d r).2 ≤ (2 : ℤ) ^ (d - 1) := by sorry

end MlDsaRound
