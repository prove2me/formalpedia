-- Prove2me | Theorems.hex_1b.hex_03.Thm_LeeYangTensors_lemma_6
-- name    : LeeYangTensors.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:14.033401+00:00
-- url     : https://prove2.me/theorems/1b030007-2a12-5f1d-83db-8351ad4e8402
-- title:
--   Lemma 6: no projector of rank $\ge2$ lies in $LY(r)$ for $r>1$
-- statement:
--   Let $r>1$. There is no $n$-qubit projector $\Pi\in LY(r)$ of rank at least $2$: every orthogonal projector $\Pi=\Pi^\dagger=\Pi^2$ whose $2n$-index tensor lies in $LY(r)$ satisfies
--
--   $$
--   \operatorname{rank}\Pi\le1 .
--   $$
--
--   This is the step that turns the limit projector $\lim_m(H^2/\lambda)^m$ in the proof of Theorem 4 into a simple top eigenvalue.
--
--   Differences from the source:
--   - reading: n-qubit projector Π → Hermitian idempotent matrix (P.IsHermitian, P * P = P); reason: the proof writes Π = Σ_j |ψ_j⟩⟨ψ_j| with orthonormal ψ_j (Eq. (13)), i.e. an orthogonal projector
--   - encoding: no projector of rank ≥ 2 → rank < 2 for every such projector; reason: contrapositive form
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Lemma 6, p. 8; proof pp. 9-10

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic

namespace LeeYangTensors

theorem lemma_6 {n : ℕ} (r : ℝ) (hr : 1 < r) (P : QubitMatrix n) (hPh : P.IsHermitian)
    (hPP : P * P = P) (hLY : IsLY r (opTensor P)) :
    P.rank < 2 := by sorry

end LeeYangTensors
