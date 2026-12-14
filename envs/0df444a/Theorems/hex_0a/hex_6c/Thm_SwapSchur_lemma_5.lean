-- Prove2me | Theorems.hex_0a.hex_6c.Thm_SwapSchur_lemma_5
-- name    : SwapSchur.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:47.717467+00:00
-- url     : https://prove2.me/theorems/0a6c47a5-b62f-5b28-9470-16024c15e3be
-- title:
--   Lemma 5: nested isotypic projectors commute, and their product is a projector
-- statement:
--   Let $M\subseteq\{1,\dots,N\}$ be a set of qudits, $M'$ its complement, $\lambda\vdash N$ and $\mu\vdash|M|$ (at most $d$ rows). Let $\Pi_\lambda$ be the $\lambda$-isotypic projector of the $N$ qudits and $\Pi_\mu$ the $\mu$-isotypic projector of the qudits in $M$. Then $[\Pi_\mu\otimes I_{M'},\Pi_\lambda]=0$, and $(\Pi_\mu\otimes I_{M'})\Pi_\lambda$ is a projector (idempotent and self-adjoint).
--
--   Differences from the source:
--   - encoding: "Π_µ ⊗ I_{M′}Π_λ is a projector" → (QΠ_λ)² = QΠ_λ and (QΠ_λ)† = QΠ_λ for Q = Π_µ ⊗ I_{M′}; reason: an orthogonal projector is an idempotent self-adjoint operator
--   - encoding: qudits labelled 1, …, N; Π_µ on the qudits of M → Fin N; the published isotypic projector of |M| qudits transported to M (qudits listed increasingly), tensored with the identity; reason: Lean convention; Π_µ does not depend on the listing because it is permutation invariant
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Lemma 5, p. 28

import Mathlib
import Definitions.hex_e2.hex_86.Def_SwapSchur_Basic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SwapSchur

open QAlgorithms.Schur

/-- **Lemma 5** (commutation of nested isotypic projectors), arXiv:2610.02103v1, p. 28.
For a subset `M` of the `N` qudits, `λ ⊢ N` and `µ ⊢ |M|` (at most `d` rows), let
`Q = Π_µ ⊗ I_{M′}` be the `µ`-isotypic projector of the qudits in `M` (identity on the complement
`M′`). Then `[Q, Π_λ] = 0`, and `Q Π_λ` is a projector (idempotent and self-adjoint). -/
theorem lemma_5 {N d : ℕ} (M : Finset (Fin N)) (lam : Partition d N) (mu : Partition d M.card) :
    let Q : Op N d := embedOn M (isoProjOn M mu)
    Q * isotypicProjector lam = isotypicProjector lam * Q ∧
    (Q * isotypicProjector lam) * (Q * isotypicProjector lam) = Q * isotypicProjector lam ∧
    (Q * isotypicProjector lam)ᴴ = Q * isotypicProjector lam := by sorry

end SwapSchur
