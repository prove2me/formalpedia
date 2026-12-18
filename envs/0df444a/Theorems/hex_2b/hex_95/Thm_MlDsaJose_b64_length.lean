-- Prove2me | Theorems.hex_2b.hex_95.Thm_MlDsaJose_b64_length
-- name    : MlDsaJose.b64_length
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:49:17.151154+00:00
-- url     : https://prove2.me/theorems/2b9502fd-e5c5-5638-bfdb-bab75ec69f17
-- title:
--   Unpadded base64url encodes n bytes to floor((4n+2)/3) symbols
-- statement:
--   **Length of unpadded base64url.** For every byte string $l$ of length $n$, the unpadded base64url encoding of $l$ has exactly $\lfloor (4n+2)/3\rfloor$ symbols: $4n/3$ for $n$ divisible by $3$, $4(n-1)/3+2$ for remainder $1$ and $4(n-2)/3+3$ for remainder $2$. Limits: the length only; the encoding's decoding and its injectivity are not claimed.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Algorithms 2, 3 and 4 (Sections 5.2 to 5.4), Table 2; RFC 9964 Sections 4 and 5; RFC 7515 Section 2; RFC 4648 Sections 4 and 5

import Mathlib
import Definitions.hex_88.hex_ea.Def_MlDsaJose

namespace MlDsaJose

/-- Unpadded base64url length (RFC 7515 Section 2): a byte string of length `n` encodes to `(4n + 2) / 3` symbols. -/
theorem b64_length (l : List Byte) : (b64 l).length = (4 * l.length + 2) / 3 := by sorry

end MlDsaJose
