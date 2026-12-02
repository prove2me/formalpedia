-- Prove2me | Theorems.hex_3b.hex_2b.Thm_P06Chain_exact_degree
-- name    : P06Chain.exact_degree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-27T12:11:34.843065+00:00
-- url     : https://prove2.me/theorems/3b2b2f4b-88ea-44fb-88f2-4d3c0ae019f0
-- title:
--   Exact minimum source degree
-- statement:
--   Let $n\geq 1$ be an integer and let $K=\mathbb{F}_2$. Work in the polynomial ring $K[x_1,\ldots,x_n,y,z]$, where all listed letters are independent formal indeterminates. Define the chain polynomials $F_i\in K[x_1,\ldots,x_n]$ by
--   $$
--   F_1=1-x_1,\qquad F_i=x_{i-1}(1-x_i)\ (2\leq i\leq n),\qquad F_{n+1}=x_n,
--   $$
--   and define $B_i=x_i^2-x_i$ for $1\leq i\leq n$. Let $F=(F_1,\ldots,F_{n+1})$ and $B=(B_1,\ldots,B_n)$, with these entries substituted into the corresponding $y$- and $z$-variables.
--
--   A certificate is any polynomial $C\in K[x_1,\ldots,x_n,y_1,\ldots,y_{n+1},z_1,\ldots,z_n]$ satisfying both formal polynomial identities
--   $$
--   C(x,0,0)=0,\qquad C(x,F,B)=1.
--   $$
--   There is no restriction that $C$ be linear in $y,z$; nonlinear dependence is allowed and essential to the intended quantifier. Both equations mean equality in the polynomial ring, not equality only on Boolean assignments or after reduction modulo the Boolean equations. The degree is the ordinary total degree of $C$ before substitution, counting every $x_i,y_j,z_k$ as degree one; it is not a degree assigned after substitution or after quotienting by an ideal.
--
--   For every $n\geq 1$, a certificate of source total degree at most $d_n=\lfloor\log_2(n+2)\rfloor$ exists, and every legal certificate has source total degree at least $d_n$.
-- source:
--   Standalone P06 candidate: see Setting and Formalization targets of this proposal. The original P06 formulation has not been identified with this candidate.

import Definitions.hex_8e.hex_b3.Def_P06Chain

/-!
Open P06 chain IPS candidate: every positive chain length admits a certificate
of the proposed degree, and no certificate has smaller degree. This theorem is
intentionally unproved; it records the candidate rather than asserting a proof.
-/

namespace P06Chain

theorem exact_degree :
    ∀ (n : Nat) (hn : 0 < n),
      ∃ C : Poly n,
        IsCertificate hn C ∧
        C.totalDegree ≤ proposedDegree n ∧
        ∀ D : Poly n,
          IsCertificate hn D →
            proposedDegree n ≤ D.totalDegree := by
  sorry

end P06Chain
