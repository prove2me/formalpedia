-- Prove2me | Theorems.hex_06.hex_87.Thm_IdentifyControl_KR_Cover_cover_polytime
-- name    : IdentifyControl.KR.Cover.cover_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:26:01.283919+00:00
-- url     : https://prove2.me/theorems/06870916-62ea-5aef-825b-7c3b6a6c0afb
-- title:
--   The Khot–Regev cover is computable in polynomial time
-- statement:
--   The cover construction of Khot and Regev is computable in polynomial time.
--
--   For fixed integers $N,\ell,L$ there is a polynomial-time computable map $E$ on words over $\{0,1,2\}$ such that for every Unique Games instance $G$ with alphabet $[N]$,
--
--   $$
--   E(\mathrm{enc}(G))=\mathrm{encS}(H(G,\ell,L)),
--   $$
--
--   where $\mathrm{enc}$ is the code `UGInst.enc` (binary numbers separated by $2$: the number of variables, the alphabet size, the number of constraints and every constraint $u,v,\pi(0),\dots,\pi(N-1)$) and $\mathrm{encS}$ appends the number of variables in unary.
--
--   With $N,\ell,L$ fixed, $H(G,\ell,L)$ has $2m(2\ell m)^L$ variables and at most $(2m(2\ell m)^L)^2L^2$ constraints, polynomially many in the length of $\mathrm{enc}(G)$; this is the efficiency claim of Lemmas 3.3, 3.4, 3.6 and 3.8 of Khot and Regev for the composite construction.
--
--   **Formalization Note** Polynomial time refers to the `CookPvsNP` Turing machine model.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 3, Lemmas 3.3, 3.4, 3.6, 3.8 ('there exists an efficient procedure')

import Mathlib
import Definitions.hex_e8.hex_e9.Def_IdentifyControl_StrongUGC
import Definitions.hex_14.hex_86.Def_IdentifyControl_KRCover

set_option autoImplicit false

namespace IdentifyControl.KR.Cover

theorem cover_polytime (N ℓ L : ℕ) :
    ∃ E : List (Fin 3) → List (Fin 3), CookPvsNP.PolyTimeComputable E ∧
      ∀ G : UGInst, G.N = N → E G.enc = encS (H G ℓ L) := by sorry

end IdentifyControl.KR.Cover
