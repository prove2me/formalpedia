-- Prove2me | Theorems.hex_12.hex_59.Thm_MlDsaRound_decompose_spec
-- name    : MlDsaRound.decompose_spec
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T00:03:05.758177+00:00
-- url     : https://prove2.me/theorems/1259de5a-bf53-5cba-ab30-c470d8364437
-- title:
--   Decompose recomposes r modulo q and its parts are in range
-- statement:
--   **Decompose recomposes and its parts are in range.** Let $q=2\gamma_2m+1$ with $\gamma_2,m>0$ (true for all three ML-DSA parameter sets, with $m=44,16,16$). For every integer $r$, $(r_1,r_0)=\mathrm{Decompose}(r)$ satisfies $r_1(2\gamma_2)+r_0\equiv r\pmod q$, $0\le r_1<m$ and $-\gamma_2\le r_0\le\gamma_2$. This includes the special case of Algorithm 36 ($r^+-r_0=q-1$ gives $(0,r_0-1)$), where the congruence holds because $q-1\equiv-1$. It restates the specification line of Algorithm 36 ("$r\equiv r_1(2\gamma_2)+r_0\bmod q$") together with the range of the outputs needed by Algorithm 40. Limits: single coefficients only.
-- source:
--   NIST FIPS 204 Section 7.4 (https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf), Algorithm 36

import Mathlib
import Definitions.hex_82.hex_ea.Def_MlDsaRound

namespace MlDsaRound

/-- FIPS 204 Algorithm 36 and Section 7.4: if `q = 2 * gamma2 * m + 1` with `gamma2, m > 0`, then
`Decompose r = (r1, r0)` satisfies `r ≡ r1 * (2 * gamma2) + r0 (mod q)`, `0 ≤ r1 < m` and
`-gamma2 ≤ r0 ≤ gamma2`. -/
theorem decompose_spec (q gamma2 m : ℕ) (hg : 0 < gamma2) (hm : 0 < m)
    (hq : q = 2 * gamma2 * m + 1) (r : ℤ) :
    (decompose q gamma2 r).1 * (2 * (gamma2 : ℤ)) + (decompose q gamma2 r).2 ≡ r [ZMOD (q : ℤ)] ∧
    0 ≤ (decompose q gamma2 r).1 ∧ (decompose q gamma2 r).1 < (m : ℤ) ∧
    -(gamma2 : ℤ) ≤ (decompose q gamma2 r).2 ∧ (decompose q gamma2 r).2 ≤ (gamma2 : ℤ) := by sorry

end MlDsaRound
