-- Prove2me | Theorems.hex_46.hex_0c.Thm_EqTransfers_lemma_4_3
-- name    : EqTransfers.lemma_4_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:03:34.947563+00:00
-- url     : https://prove2.me/theorems/460c2ec5-baf0-5c32-af68-6bd46b3c944b
-- title:
--   Lemma 4.3 — SETE exists; (π_NE, 0) is a SETE for every Nash equilibrium
-- statement:
--   For any finite game (utilities in $[0,1]$) a SETE exists. Moreover, for any (mixed) Nash equilibrium $\pi_{NE}$, the pair $(\pi_{NE},0)$ is a SETE.
--
--   Differences from the source:
--   - encoding: players [N], finite action sets A_i → players Fin N, finite nonempty types S i (Δ_{A_i} nonempty), utilities in [0,1] as IsUnitGame; reason: Lean convention; same instances
--   - encoding: Nash equilibrium → AGT.IsMixedNash (no profitable unilateral deviation to any lottery); reason: the published definition of mixed Nash equilibrium; deviations to lotteries and to pure actions are equivalent
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Lemma 4.3, p. 8

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_ae.hex_37.Def_EqTransfers_SETE

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Lemma 4.3** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Lemma 4.3, p. 8). For any finite game, SETE always exists. Moreover, for any
Nash equilibrium `π_NE`, the pair `(π_NE, 0)` is a SETE.

**Formalization Note.** A finite game: players `Fin N`, finite nonempty action types `S i`,
utilities in `[0,1]` (`IsUnitGame`). Nash equilibrium is the published `AGT.IsMixedNash`
(mixed profile, no profitable unilateral deviation to any lottery). The zero payment plan is
`fun _ _ => 0`. -/
theorem lemma_4_3 (u : Fin N → (∀ i, S i) → ℝ) (hU : IsUnitGame u) :
    (∃ (π : ∀ i, S i → ℝ) (p : Fin N → Fin N → ℝ), IsSETE u π p) ∧
      ∀ π : ∀ i, S i → ℝ, AGT.IsMixedNash u π → IsSETE u π (fun _ _ => 0) := by sorry

end EqTransfers
