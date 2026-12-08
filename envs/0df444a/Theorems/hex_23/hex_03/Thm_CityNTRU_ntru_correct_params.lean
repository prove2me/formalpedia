-- Prove2me | Theorems.hex_23.hex_03.Thm_CityNTRU_ntru_correct_params
-- name    : CityNTRU.ntru_correct_params
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:03.770114+00:00
-- url     : https://prove2.me/theorems/230302e3-4679-5d54-b788-840006625b54
-- title:
--   No decryption failure from the weights: $p\,(2d_r+d_f)<q$
-- statement:
--   Setting: $N\ge1$; an element of $\mathbb{Z}[x]/(x^N-1)$ (or of $\mathbb{Z}_q[x]/(x^N-1)$) is its coefficient vector indexed by $\mathbb{Z}/N$, and $*$ is the cyclic convolution $(a*b)_k=\sum_i a_ib_{k-i}$ with unit $1$. $\|a\|_\infty=\max_i|a_i|$, $\|a\|_1=\sum_i|a_i|$. Reduction mod $q$ is coefficientwise and the centred lift takes each coefficient to its representative in $(-q/2,q/2]$. NTRUEncrypt with parameters $N,p,q\ge1$: the public key is $h=p\,f_q*g \bmod q$, a message $m$ is encrypted with blinding polynomial $r$ as $e=r*h+m \bmod q$, and decryption computes the centred lift $a$ of $f*e \bmod q$ and returns $f_p*a \bmod p$. Let $f_q*f\equiv1\pmod q$ and $f_p*f\equiv1\pmod p$. If $\|g\|_\infty\le1$, $2\|m\|_\infty\le p$, $\|r\|_1\le d_r$, $\|f\|_1\le d_f$ and $$p\,(2d_r+d_f)<q,$$ then decrypting $e=r*h+m\bmod q$ returns $m\bmod p$. For ternary $r$, $f$ the bounds $d_r$, $d_f$ are the numbers of nonzero coefficients.
-- source:
--   cf. J. Hoffstein, J. Pipher, J. H. Silverman, NTRU: a ring-based public key cryptosystem, ANTS-III 1998 — the condition for decryption to succeed, in deterministic worst-case form (the paper argues about the typical width of $p\,r*g+f*m$) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_d6.hex_3c.Def_CityNTRU

namespace CityNTRU

/-- **No decryption failure from the weights (cf. HPS98, worst-case form).**
If `g` is ternary (`‖g‖_∞ ≤ 1`), the message coefficients satisfy `|m_i| ≤ p/2` (`2‖m‖_∞ ≤ p`),
`‖r‖_1 ≤ d_r`, `‖f‖_1 ≤ d_f` (for ternary `r`, `f` these are the numbers of nonzero
coefficients) and `p·(2·d_r + d_f) < q`, then decryption returns `m mod p`. -/
theorem ntru_correct_params (N p q dr df : ℕ) [NeZero N] [NeZero p] [NeZero q]
    (f g r m : ZMod N → ℤ) (fq : ZMod N → ZMod q) (fp : ZMod N → ZMod p)
    (hfq : conv fq (red q f) = one) (hfp : conv fp (red p f) = one)
    (hg : normInf g ≤ 1) (hm : 2 * normInf m ≤ p)
    (hr : normOne r ≤ dr) (hf : normOne f ≤ df)
    (hq : p * (2 * dr + df) < q) :
    dec p q f fp (enc q (pubKey p q fq g) r m) = red p m := by
  sorry

end CityNTRU
