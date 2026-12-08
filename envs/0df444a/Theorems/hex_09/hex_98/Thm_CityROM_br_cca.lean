-- Prove2me | Theorems.hex_09.hex_98.Thm_CityROM_br_cca
-- name    : CityROM.br_cca
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:52.711216+00:00
-- url     : https://prove2.me/theorems/09983b76-d2fc-5f05-8141-ac5354fe6530
-- title:
--   §3.2 Theorem (BR93, CCA): $(f(r),G(r)+x,H(r,x))$ is IND-CCA2 from one-wayness
-- statement:
--   Let $P$ be a trapdoor permutation family on a finite set $X$ with correct inversion ($\mathrm{inv}_t(f_k(x))=x$), let $M$ be a finite abelian group and $T$ a finite set, and let $G:X\to M$, $H:X\times M\to T$ be random oracles. The scheme encrypts $x$ as $(f_k(r),\,G(r)+x,\,H(r,x))$; decryption of $(a,c,t)$ computes $r=\mathrm{inv}(a)$, $x=c-G(r)$ and returns $x$ if $H(r,x)=t$, else rejects. In the IND-CCA2 game the adversary $A$ receives $k$, queries $G$ and $H$ (unboundedly), asks once for the challenge on $(m_0,m_1)$, and queries a decryption oracle that refuses the issued challenge. If $A$ makes at most $q_D$ decryption queries on every path, then
--   $$\mathrm{Adv}^{\mathrm{cca}}(A)\le 2\,\mathrm{Adv}^{\mathrm{ow}}_P\bigl(\mathsf{ccaRed}(P,A)\bigr)+\frac{2q_D}{|T|}.$$
--   The fixed inverter $\mathsf{ccaRed}(P,A)$, on $(k,y)$, runs $A$ once with its own uniform tables for $G,H$ and challenge $(y,c,\tau)$ for uniform $c,\tau$; it answers a decryption query $(a,c',t')$ with the plaintext extractor (the first logged $H$-query $(r,x)$ with $f_k(r)=a$, $G(r)+x=c'$, $H(r,x)=t'$ gives $x$; otherwise reject), never using the trapdoor, and outputs the first logged $G$-query or $H$-query point $r$ with $f_k(r)=y$.
--
--   BR93 state this asymptotically; their Appendix A accounting gives $4n/|T|$ with $n$ the total number of oracle queries, and the bound here charges only decryption queries.
--
--   **Formalization Note** Probabilities are normalized counts over finite types (`prob`, $0$ on an empty type); the random oracle is a uniform element of the finite function type. Query bounds hold on every path of the adversary's oracle tree, counted with repetition; adversaries are otherwise unbounded with finite coins.
-- source:
--   M. Bellare, P. Rogaway, Random oracles are practical: a paradigm for designing efficient protocols, ACM CCS 1993, https://doi.org/10.1145/168588.168596 (author copy https://cseweb.ucsd.edu/~mihir/papers/ro.pdf), §3.2 "Theorem" (unnumbered; chosen-ciphertext security of $E^{G,H}(x)=f(r)\|G(r)\oplus x\|H(rx)$), proof in Appendix A. The bound $2\,\mathrm{Adv}^{\mathrm{ow}}+2q_D/|T|$ is a tighter accounting than the paper's $2\,\mathrm{Adv}^{\mathrm{ow}}+4n/|T|$ ($n$ = total oracle queries)

import Mathlib
import Definitions.hex_e7.hex_c7.Def_CityROM

namespace CityROM

/-- **Bellare–Rogaway 1993, IND-CCA2 scheme `(f(r), G(r) + x, H(r, x))`.** For every
correct trapdoor permutation family `P` and every IND-CCA2 adversary `A` making at most
`qD` decryption queries on every path (any number of `G`, `H` queries),
`Adv^cca(A) ≤ 2 · Adv^ow_P(ccaRed P A) + 2 qD / |T|`, where the fixed inverter `ccaRed`
answers decryption queries with the plaintext extractor (no trapdoor) and outputs a logged
query `r` with `f(r)` equal to its input. -/
theorem br_cca {X M T : Type} [Fintype X] [DecidableEq X] [AddCommGroup M] [Fintype M]
    [DecidableEq M] [Fintype T] [DecidableEq T] (P : TDP X) (hP : P.Correct) (qD : ℕ)
    (A : OAdv P.K (DQ X M T) (DA X M T) Bool) (hA : A.NumQ DQ.isDec qD) :
    advCCA P A ≤ 2 * advOW P (ccaRed P A) + 2 * (qD : ℝ) / Fintype.card T := by
  sorry

end CityROM
