-- Prove2me | Theorems.hex_1b.hex_84.Thm_EqTransfers_lemma_5_2
-- name    : EqTransfers.lemma_5_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:04:11.37484+00:00
-- url     : https://prove2.me/theorems/1b84ad3e-09c2-5e72-b1c9-97b31959ac41
-- title:
--   Lemma 5.2 — an ε-stationary point of SW is a 3ε-approximate SETE with a suitable payment plan
-- statement:
--   In a polymatrix game, fix $\epsilon\ge0$ and let $\pi$ be an $\epsilon$-stationary point of $SW$: $\frac1\lambda\|\mathrm{Proj}(\pi+\lambda\nabla SW(\pi))-\pi\|\le\epsilon$ for every $\lambda>0$. Then some payment plan $p$ makes $(\pi,p)$ a $3\epsilon$-approximate SETE.
--
--   Differences from the source:
--   - reading: polymatrix neighbour sets N(i) (p. 6), not said to exclude i → IsPolymatrix requires i ∉ N(i); reason: U_{i,j} is the two-player game between i and a neighbour j (p. 6), so j ≠ i
--   - encoding: ∇SW of SW : ×Δ_{A_i} → [0,N] → gradSW, the Fréchet gradient of the multilinear polynomial (3.1) on all of ×ℝ^{A_i}; reason: the gradient of Lemma B.2; the statement is unchanged by adding a constant to a player's block, so any extension gives the same claim
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Lemma 5.2, p. 11

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_ae.hex_37.Def_EqTransfers_SETE

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Lemma 5.2** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Lemma 5.2, p. 11). Consider any polymatrix game and fix `ε ≥ 0`. Let `π` be
an (ε-Stationary Point) of the social welfare function `SW`. Then there exists a payment plan `p`
such that `(π, p)` is a `3ε`-approximate SETE.

**Formalization Note.** `IsEpsStationary u ε π`: `π` is a profile and
`(1/λ)‖Proj(π + λ∇SW(π)) − π‖ ≤ ε` for every `λ > 0`, with the genuine Euclidean gradient and
norm. -/
theorem lemma_5_2 (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hP : IsPolymatrix u nbr V) (ε : ℝ) (hε : 0 ≤ ε)
    (π : ∀ i, S i → ℝ) (hπ : IsEpsStationary u ε π) :
    ∃ p : Fin N → Fin N → ℝ, IsApproxSETE u (3 * ε) π p := by sorry

end EqTransfers
