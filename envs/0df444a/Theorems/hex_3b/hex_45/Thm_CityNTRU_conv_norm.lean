-- Prove2me | Theorems.hex_3b.hex_45.Thm_CityNTRU_conv_norm
-- name    : CityNTRU.conv_norm
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:00.300169+00:00
-- url     : https://prove2.me/theorems/3b454376-026f-5746-9a92-2451a41dabbb
-- title:
--   Norm of a convolution product: $\|a*b\|_\infty\le\|a\|_1\|b\|_\infty$
-- statement:
--   Setting: $N\ge1$; an element of $\mathbb{Z}[x]/(x^N-1)$ (or of $\mathbb{Z}_q[x]/(x^N-1)$) is its coefficient vector indexed by $\mathbb{Z}/N$, and $*$ is the cyclic convolution $(a*b)_k=\sum_i a_ib_{k-i}$ with unit $1$. $\|a\|_\infty=\max_i|a_i|$, $\|a\|_1=\sum_i|a_i|$. Reduction mod $q$ is coefficientwise and the centred lift takes each coefficient to its representative in $(-q/2,q/2]$. For all integer $a,b$: $\|a*b\|_\infty\le\|a\|_1\,\|b\|_\infty$, $\ \|a\|_1\le N\,\|a\|_\infty$, and hence $\|a*b\|_\infty\le N\,\|a\|_\infty\,\|b\|_\infty$.
-- source:
--   folklore; used in the decryption criterion of J. Hoffstein, J. Pipher, J. H. Silverman, NTRU: a ring-based public key cryptosystem, ANTS-III 1998 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_d6.hex_3c.Def_CityNTRU

namespace CityNTRU

/-- **Norm of a convolution product.** In `ℤ[x]/(x^N - 1)`,
`‖a * b‖_∞ ≤ ‖a‖_1 · ‖b‖_∞`, `‖a‖_1 ≤ N · ‖a‖_∞`, and hence
`‖a * b‖_∞ ≤ N · ‖a‖_∞ · ‖b‖_∞`. -/
theorem conv_norm (N : ℕ) [NeZero N] (a b : ZMod N → ℤ) :
    normInf (conv a b) ≤ normOne a * normInf b ∧
    normOne a ≤ N * normInf a ∧
    normInf (conv a b) ≤ N * normInf a * normInf b := by
  sorry

end CityNTRU
