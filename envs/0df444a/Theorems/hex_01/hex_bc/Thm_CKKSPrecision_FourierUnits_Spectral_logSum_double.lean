-- Prove2me | Theorems.hex_01.hex_bc.Thm_CKKSPrecision_FourierUnits_Spectral_logSum_double
-- name    : CKKSPrecision.FourierUnits.Spectral.logSum_double
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:10:03.451667+00:00
-- url     : https://prove2.me/theorems/01bc62f3-d4a2-5ec2-91e2-46bcf1ac89d4
-- title:
--   Distribution relation for twisted log sums
-- statement:
--   With the twisted logarithmic sums
--   $$
--   \mathcal S(q,k)=\sum_{j=0}^{2^{q+1}-1} e^{-2\pi i jk/2^{q+1}}\log\bigl|1-\zeta_{2^{q+3}}^{5^j}\bigr|,\qquad \zeta_M=e^{2\pi i/M},
--   $$
--   one has for all $q,k\ge0$
--   $$
--   \mathcal S(q+1,2k)=\mathcal S(q,k).
--   $$
--
--   This is the distribution relation for cyclotomic numbers: since $5^{2^{q+1}}\equiv1+2^{q+3}\pmod{2^{q+4}}$, the terms $j$ and $j+2^{q+1}$ at level $2^{q+4}$ involve $x$ and $-x$ with $x=\zeta_{2^{q+4}}^{5^j}$, and $|1-x|\,|1+x|=|1-x^2|$ with $x^2=\zeta_{2^{q+3}}^{5^j}$. It reduces every even frequency to a primitive (odd) frequency at a smaller conductor.
-- source:
--   Liang, Liu, Fang, Ding, A New Approach to Reducing Modulus Requirements in Homomorphic Computation: Precision Allocation in CKKS, STOC 2027 submission #148, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/148.pdf, Lemma 4.1 (p. 8) spectral nonvanishing; distribution relation, Washington Lemma 8.1 proof

import Definitions.hex_1f.hex_f1.Def_CKKSPrecision_FourierUnits_logSum

set_option autoImplicit false

namespace CKKSPrecision.FourierUnits.Spectral

theorem logSum_double (q k : ℕ) : logSum (q + 1) (2 * k) = logSum q k := by sorry

end CKKSPrecision.FourierUnits.Spectral
