-- Prove2me | Theorems.hex_28.hex_08.Thm_MlDsaHint_hintBitUnpack_hintBitPack
-- name    : MlDsaHint.hintBitUnpack_hintBitPack
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T03:03:43.950486+00:00
-- url     : https://prove2.me/theorems/28089f94-3b0d-542a-94df-f3b0521de07b
-- title:
--   HintBitUnpack inverts HintBitPack on hints with at most omega ones
-- statement:
--   **Hint round trip.** Let $\omega<256$ and let $\mathbf h$ be a list of $k$ sets of positions in $\{0,\dots,255\}$ with at most $\omega$ elements in total. Then decoding the encoding of $\mathbf h$ with HintBitUnpack (Algorithm 21) succeeds and returns $\mathbf h$. Limits: this is the honest direction; it does not say what happens to other byte strings, and the number of polynomials is the $k$ of the byte string length $\omega+k$.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Section 7.1, Algorithms 20 and 21; Section 7.2 (sigEncode, Algorithms 26 and 27)

import Mathlib
import Definitions.hex_ab.hex_57.Def_MlDsaHint

namespace MlDsaHint

/-- Round trip (FIPS 204 Algorithms 20 and 21): for a hint with at most `ω` ones in total (`ω < 256`, so that
counts fit in a byte), decoding its encoding returns the same hint. -/
theorem hintBitUnpack_hintBitPack (ω k : ℕ) (hω : ω < 256) (h : List (Finset (Fin 256)))
    (hk : h.length = k) (hw : (h.map Finset.card).sum ≤ ω) :
    hintBitUnpack ω k (hintBitPack ω h) = some h := by sorry

end MlDsaHint
