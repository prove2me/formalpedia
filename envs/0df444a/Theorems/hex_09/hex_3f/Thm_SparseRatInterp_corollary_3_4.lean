-- Prove2me | Theorems.hex_09.hex_3f.Thm_SparseRatInterp_corollary_3_4
-- name    : SparseRatInterp.corollary_3_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:09:55.777481+00:00
-- url     : https://prove2.me/theorems/093fa93e-b1de-45b8-b298-8c6b1495c904
-- title:
--   Corollary 3.4 — $\deg_u\gcd_{F(z)[u]}(p(\widehat R_i),q(\widehat R_i))=\deg_{x_i}\gcd_{K_i[x_i]}(p,q)$ for $p,q\in\mathcal P(n,s,d)$
-- statement:
--   Set $S=s^{2d}$, $D=2d^2$, $m=(nDS)^2$ and $\Gamma=G^{KS}_{(m)}$, and for $i\in[n]$ let $\widehat R_i(z,u)=(\Gamma_1(z),\dots,\Gamma_{i-1}(z),u,\Gamma_{i+1}(z),\dots,\Gamma_n(z))$. Let $p,q\in\mathcal P(n,s,d)$ be non-zero, fix $i\in[n]$, let $K_i=F(x_{\ne i})$, and set $P=p(\widehat R_i)$, $Q=q(\widehat R_i)$. Then
--
--   $$
--   \deg_u\gcd_{F(z)[u]}(P,Q)=\deg_{x_i}\gcd_{K_i[x_i]}(p,q).
--   $$
--
--   In particular, the substitution preserves coprimality over the respective coefficient fields.
--
--   **Formalization Note** The prime of the generator is any prime in $[m,2m]$ and the nodes are any distinct elements. $P$ and $Q$ are elements of $F[z][u]$ and their gcd is taken after base change to the fraction field of $F[z]$. On the right, $p$ is viewed as a polynomial in $u=x_i$ by `uniIn i p` and the gcd is taken over the fraction field $F(x)$ of $F[x]$, which contains $K_i$; the degree of the gcd of two polynomials of $K_i[u]$ does not change under this field extension.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Corollary 3.4 and eqs. (4), (5), p. 12

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem corollary_3_4 {F : Type} [Field F] (n s d q : ℕ)
    (hq : q.Prime) (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F)
    (hα : Function.Injective α) (hβ : Function.Injective β)
    (p p' : MvPolynomial (Fin n) F) (hp : p ≠ 0) (hp' : p' ≠ 0)
    (hpP : InP s d p) (hpP' : InP s d p') (i : Fin n) :
    gcdDeg
        ((MvPolynomial.aeval (revGen n (paramM n s d) q α β i) p).map
          (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))))
        ((MvPolynomial.aeval (revGen n (paramM n s d) q α β i) p').map
          (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F)))) =
      gcdDeg
        ((uniIn i p).map
          (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))))
        ((uniIn i p').map
          (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)))) := by sorry

end SparseRatInterp
