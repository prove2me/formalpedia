-- Prove2me | Theorems.hex_38.hex_dc.Thm_EqTransfers_corollary_5_4
-- name    : EqTransfers.corollary_5_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:04:11.31832+00:00
-- url     : https://prove2.me/theorems/38dc6283-dbd9-5252-8034-806396d487ef
-- title:
--   Corollary 5.4 — every welfare maximizer of a polymatrix game is supported as a SETE
-- statement:
--   In a polymatrix game, for every profile $\pi\in\arg\max_{\pi'\in\times_i\Delta_{A_i}}SW(\pi')$ there is a payment plan $p$ such that $(\pi,p)$ is a SETE.
--
--   Differences from the source:
--   - reading: polymatrix neighbour sets N(i) (p. 6), not said to exclude i → IsPolymatrix requires i ∉ N(i); reason: U_{i,j} is the two-player game between i and a neighbour j (p. 6), so j ≠ i
--   - encoding: π ∈ argmax SW over ×Δ_{A_i} → π a profile with SW π′ ≤ SW π for every profile π′; reason: definition of argmax
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Corollary 5.4, p. 13

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_ae.hex_37.Def_EqTransfers_SETE

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Corollary 5.4** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Corollary 5.4, p. 13). Consider any polymatrix game. For any strategy profile
`π` that maximizes social welfare over `×_i Δ_{A_i}`, there exists a payment plan `p` such that
`(π, p)` is a SETE. -/
theorem corollary_5_4 (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hP : IsPolymatrix u nbr V)
    (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π)
    (hmax : ∀ π' : ∀ i, S i → ℝ, AGT.IsMixedProfile π' → socialWelfare u π' ≤ socialWelfare u π) :
    ∃ p : Fin N → Fin N → ℝ, IsSETE u π p := by sorry

end EqTransfers
