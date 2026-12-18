-- Prove2me | Theorems.hex_35.hex_d8.Thm_CoherentQLDPC_proposition_4
-- name    : CoherentQLDPC.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:22:58.019437+00:00
-- url     : https://prove2.me/theorems/35d89988-73dd-5583-9d31-319ff46ba162
-- title:
--   Proposition 4 — a noisy constant-depth circuit is the ideal circuit followed by a local coherent error
-- statement:
--   Let $G=G_D\cdots G_1$, $G_t=\prod_{a}g_{t,a}$, be an ideal circuit of unitary gates, each supported on a nonempty set $S_{t,a}$ of at most $r$ qubits, the supports being pairwise disjoint within each layer. Let $\tilde g_{t,a}$ be noisy unitary gates on the same supports and $\tilde G$ the noisy circuit.
--
--   **Proposition 4.** There are a common angle $\eta\ge0$ and Hermitian operators $h_{t,a}$ supported on $S_{t,a}$ with $\|h_{t,a}\|\le1$ such that
--   $$\tilde g_{t,a}=e^{-i\eta h_{t,a}}\,g_{t,a}\quad\text{for every gate},$$
--   and, with this $\eta$,
--   $$\tilde G=U\,G$$
--   for a local coherent error $U$ in the sense of (A2) of depth at most $Dr^{2D-1}$ and support bound $r^D$: every generator $h'$ of $U$ is Hermitian with $\|h'\|\le1$ and $1\le|\mathrm{supp}\,h'|\le r^D$, and the supports are pairwise disjoint within each layer.
--
--   This links the code-capacity analysis to miscalibrated constant-depth logical operations: their coherent imperfections are local coherent errors of constant depth and support.
--
--   **Formalization Note** The depth bound is realized by a circuit with exactly $Dr^{2D-1}$ layers, some of which may be empty. Each generator of $U$ carries a designated support of at most $r^D$ qubits on which it is supported, and it is required to be non-scalar, which is exactly $1\le|\mathrm{supp}\,h'|$. The printed proof's choice (A8), $h=0$ when $\eta=0$, would give generators with empty support; the statement does not depend on that choice ($\eta$ is existential).
--
--   Differences from the source:
--   - reading: all physical gates have support size at most r, with D = O(1), r = O(1) → gate supports are nonempty sets of at most r qubits, r ≥ 1, D arbitrary; reason: the O(1) are remarks, not hypotheses; a physical gate acts on at least one qubit
--   - encoding: U is a local coherent error in Eq. (A2), generators with 1 ≤ |supp h| ≤ r^D and supports pairwise disjoint within a layer → a circuit whose locations carry designated nonempty supports of at most r^D qubits, pairwise disjoint within each layer, each generator supported on its designated set and non-scalar; reason: a non-scalar operator supported on S has 1 ≤ |supp h| ≤ |S|, and conversely one designates S = supp h; same class of circuits
--   - encoding: depth at most D r^{2D−1} → a circuit with exactly D r^{2D−1} layers, some possibly empty; reason: empty layers act as the identity
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Proposition 4, eqs. (A3)–(A5), p. 7

import Mathlib
import Definitions.hex_b1.hex_5c.Def_CoherentQLDPC_Noise

open Matrix
open scoped ENNReal

namespace CoherentQLDPC

/-- **Proposition 4 (noisy constant-depth logical operations)**, arXiv:2609.20537v1, p. 7.
An ideal depth-`D` circuit `G = G_D ⋯ G_1`, `G_t = ∏_a g_{t,a}`, of unitary gates on nonempty
supports `S_{t,a}` of size `≤ r`, pairwise disjoint within each layer, and noisy unitary gates
`g̃_{t,a}` on the same supports: (i) there are a common `η ≥ 0` and Hermitian `h_{t,a}` supported on
`S_{t,a}` with `‖h_{t,a}‖ ≤ 1` and `g̃_{t,a} = e^{−iηh_{t,a}} g_{t,a}`; (ii) with this `η`,
`G̃ = U G` for a local coherent error `U` of depth `D r^{2D−1}` and support bound `r^D` in the
sense of (A2): every generator of `U` is non-scalar (`1 ≤ |supp h|`) and supported on a designated
set of at most `r^D` qubits, these sets being pairwise disjoint within each layer. -/
theorem proposition_4 {n D r : ℕ} (hr : 1 ≤ r) (size : Fin D → ℕ)
    (S : Loc size → Finset (Fin n))
    (hS_ne : ∀ α, (S α).Nonempty) (hS_card : ∀ α, (S α).card ≤ r)
    (hS_disj : ∀ (t : Fin D) (a b : Fin (size t)), a ≠ b → Disjoint (S ⟨t, a⟩) (S ⟨t, b⟩))
    (g g' : Loc size → QOp n)
    (hg : ∀ α, g α ∈ Matrix.unitaryGroup (Qb n) ℂ ∧ SupportedOn (g α) (S α))
    (hg' : ∀ α, g' α ∈ Matrix.unitaryGroup (Qb n) ℂ ∧ SupportedOn (g' α) (S α)) :
    ∃ η : ℝ, 0 ≤ η ∧
      (∃ h : Loc size → QOp n, ∀ α, (h α).IsHermitian ∧ opNorm (h α) ≤ 1 ∧
          SupportedOn (h α) (S α) ∧
          g' α = NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h α) * g α) ∧
      ∃ U : Circuit n (D * r ^ (2 * D - 1)) (r ^ D),
        (∀ (β : Loc U.size) (c : ℂ), U.gen β ≠ c • (1 : QOp n)) ∧
        layeredProd g' = U.unitary η * layeredProd g := by sorry

end CoherentQLDPC
