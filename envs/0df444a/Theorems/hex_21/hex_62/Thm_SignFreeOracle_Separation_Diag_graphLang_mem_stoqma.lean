-- Prove2me | Theorems.hex_21.hex_62.Thm_SignFreeOracle_Separation_Diag_graphLang_mem_stoqma
-- name    : SignFreeOracle.Separation.Diag.graphLang_mem_stoqma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:58:56.207673+00:00
-- url     : https://prove2.me/theorems/2162e517-7db7-49a8-82cc-61efaa44b113
-- title:
--   The graph language is in $\mathrm{StoqMA}^O$
-- statement:
--   For every family of graph blocks $(G_m,\pi_m)_m$, the promise problem $\mathtt{graphLang}(G_\bullet)$ belongs to $\mathrm{StoqMA}^O$ for the joined oracle $O=\mathtt{joinedOracle}(G_\bullet,\pi_\bullet)$.
--
--   This is the StoqMA protocol of Lemma 3.3 and Proposition 3.4 of the source, adapted to the joined oracle. For inputs of length $n$, with $m=15n^3\lfloor\log_2 n\rfloor^2$ and $D=2^{\lfloor\log_2 n\rfloor+1}\in(n,2n]$, the verifier performs a Hadamard test of the walk involution of graph block $m$ on the witness label register, a uniform $\log_2 D$-qubit position register and a flag qubit. It accepts with probability
--   $$\frac12+\frac{\langle\psi|A_{G_m,\pi_m}|\psi\rangle}{2D},$$
--   which is at least $3/4$ for a top eigenvector when $\lambda_{\max}\ge n$, and at most $1/2+2/\sqrt n\le 9/16$ for every witness when $\lambda_{\max}\le4\sqrt n$ and $n\ge1024$.
-- source:
--   Hamoudi-Le Borgne-Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs (arXiv 2601), Sec. 3.1, Lemma 3.3 / Proposition 3.4 (Hadamard-test verifier for the largest eigenvalue)

import Definitions.hex_03.hex_5e.Def_SignFreeOracle_Separation_Diag
import Definitions.hex_0f.hex_d7.Def_SignFreeOracle_Separation_StoqMA

set_option autoImplicit false

namespace SignFreeOracle.Separation.Diag

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

theorem graphLang_mem_stoqma (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) :
    graphLang Gs ∈ StoqMA (joinedOracle Gs πs) := by sorry

end SignFreeOracle.Separation.Diag
