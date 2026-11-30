-- Prove2me | Theorems.hex_40.hex_2a.Thm_NetworkEquilibriumCLS_LinearNash_phi_kkt_iff
-- name    : NetworkEquilibriumCLS.LinearNash.phi_kkt_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:22:19.384736+00:00
-- url     : https://prove2.me/theorems/402ac0ae-0616-5cde-967d-9862879b99e7
-- title:
--   KKT points of the explicit quadratic $\Phi$ are the KKT points of the potential (6)
-- statement:
--   Let $m,n\ge1$, $p$ a rational quadratic on $[0,1]^m$, $h$ an integer bilinear polynomial on $n$ bits, and let $\Phi$ (`phiQuadratic p h`) be the explicit rational quadratic of Section 4.1 on the $n(2m+2)$ flat coordinates, built from the normalized $p'=p/\lambda$. Then
--
--   1. $\Phi$ is bilinear: all its diagonal entries vanish;
--   2. for every real vector $z$ on the flat coordinates, $z$ is a KKT point of $\Phi$ on the box if and only if $v=z\circ\mathrm{coordIndex}$ is a KKT point (with genuine coordinate partial derivatives) of the potential
--   $$\Phi(x,y,s,s')=h(\tilde b)+\sum_q\Big(\tfrac{\tau^2}4\hat P(x_q,y_q)+\tfrac\tau4\bar s_q\sum_jd_{q,j}-\tfrac18s_qs'_q\Big)$$
--   of Eq. (6) for $p'$ and $h$.
--
--   This identifies the Bilinear-KKT instance produced by the reduction of Theorem 4.5 with the potential analysed in Lemmas 4.1–4.4: the potential is a square-free polynomial whose monomial coefficients are the entries of $\Phi$, so its gradient is $Qz+c$.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 4.1 (pp.10-11), Eqs. (4)-(6); Theorem 4.5 (p.14)

import Mathlib
import Definitions.hex_3e.hex_d2.Def_NetworkEquilibriumCLS_LinearNash_BilinearPotential
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding

namespace NetworkEquilibriumCLS.LinearNash

theorem phi_kkt_iff : ∀ (m n : ℕ), 0 < m → 0 < n → ∀ (p : Quadratic m) (h : BooleanPolynomial n),
    IsBilinear (phiQuadratic p h) ∧ ∀ z : Fin (n * (2 * m + 2)) → ℝ,
      (QuadraticKKT (phiQuadratic p h) z ↔
        FunctionKKT (potential (normalizeQ p) h) (fun c => z (coordIndex c))) := by sorry

end NetworkEquilibriumCLS.LinearNash
