-- Prove2me | Theorems.hex_24.hex_fc.Thm_BipartiteQS_SchurWeyl_lemma_1_12
-- name    : BipartiteQS.SchurWeyl.lemma_1_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:03:50.799765+00:00
-- url     : https://prove2.me/theorems/24fceb5f-c91d-50e1-b1e1-64ef1754bce7
-- title:
--   Lemma 1.12 — absorption identities $r r_T=r_T$, $\mathrm{sgn}(c)c\,c_T=c_T$, $r e_T\,\mathrm{sgn}(c)c=e_T$, and $e_T$ is the unique such element up to scalars
-- statement:
--   Let $T$ be a standard Young tableau of frame $\lambda\vdash k$, $r\in R(T)$ and $c\in C(T)$. In $\mathcal A(S_k)$:
--   $$r\,r_T=r_T\,r=r_T\ (1.11),\qquad \mathrm{sgn}(c)\,c\,c_T=\mathrm{sgn}(c)\,c_T\,c=c_T\ (1.12),\qquad r\,e_T\,\mathrm{sgn}(c)\,c=e_T\ (1.13).$$
--   Moreover, any $e\in\mathcal A(S_k)$ with $r\,e\,\mathrm{sgn}(c)\,c=e$ for all $r\in R(T)$ and $c\in C(T)$ is a scalar multiple of $e_T$.
--
--   Differences from the source:
--   - encoding: elements of A(S_k); sgn(c) c → MonoidAlgebra ℂ (Perm (Fin k)); single c (sgn c); reason: same objects
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Lemma 1.12, p. 12

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions
import Definitions.hex_61.hex_97.Def_BipartiteQS_SchurWeyl_Young

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl

open Matrix
open scoped Kronecker

/-- **Lemma 1.12** (Christandl, arXiv:quant-ph/0604183v1, p. 12). Let `T` be a standard Young
tableau of frame `λ ⊢ k`, `r ∈ R(T)` and `c ∈ C(T)`. Then in `A(S_k)`
`r r_T = r_T r = r_T` (1.11), `sgn(c) c c_T = sgn(c) c_T c = c_T` (1.12) and
`r e_T sgn(c) c = e_T` (1.13); and `e_T` is the only element, up to a scalar multiple, for which
(1.13) holds for all `r ∈ R(T)` and `c ∈ C(T)`. -/
theorem lemma_1_12 (k : ℕ) (fr : Frame k k) (T : StdTableau fr) :
    -- (1.11)
    (∀ r ∈ rowGroup T.1,
      MonoidAlgebra.single r (1 : ℂ) * rowSym T.1 = rowSym T.1 ∧
        rowSym T.1 * MonoidAlgebra.single r (1 : ℂ) = rowSym T.1) ∧
    -- (1.12)
    (∀ c ∈ colGroup T.1,
      MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) * colSym T.1 = colSym T.1 ∧
        colSym T.1 * MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) = colSym T.1) ∧
    -- (1.13)
    (∀ r ∈ rowGroup T.1, ∀ c ∈ colGroup T.1,
      MonoidAlgebra.single r (1 : ℂ) * youngSym T.1 *
        MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) = youngSym T.1) ∧
    -- uniqueness of `e_T` up to a scalar
    (∀ e : MonoidAlgebra ℂ (Equiv.Perm (Fin k)),
      (∀ r ∈ rowGroup T.1, ∀ c ∈ colGroup T.1,
        MonoidAlgebra.single r (1 : ℂ) * e *
          MonoidAlgebra.single c ((Equiv.Perm.sign c : ℤ) : ℂ) = e) →
      ∃ z : ℂ, e = z • youngSym T.1) := by sorry

end BipartiteQS.SchurWeyl
