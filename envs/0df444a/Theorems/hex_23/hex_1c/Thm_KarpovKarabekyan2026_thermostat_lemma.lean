-- Prove2me | Theorems.hex_23.hex_1c.Thm_KarpovKarabekyan2026_thermostat_lemma
-- name    : KarpovKarabekyan2026.thermostat_lemma
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:15:28.173061+00:00
-- url     : https://prove2.me/theorems/231c842b-d408-5378-8c9d-aa92291db674
-- title:
--   Lemma 5 (thermostat): for 0 <= e < M_l, exactly one configuration ends in each colour (open)
-- statement:
--   For positive sizes m_1, ..., m_l and 0 <= e < M_l, for each colour γ there is exactly one configuration for e with last colour γ.
-- source:
--   A. Karpov and D. Karabekyan, A Proof of the Kelly-Qi Conjecture on the Range of Borda's Rule, arXiv:2612.15764 (2026), Lemma 5

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

namespace KarpovKarabekyan2026

open Finset

theorem thermostat_lemma (ℓ : ℕ) (m : Fin (ℓ + 1) → ℕ) (hpos : ∀ k, 0 < m k) (e : ℕ)
    (he : e < ∑ k, m k) (γ : Bool) :
    ∃! c : Fin (ℓ + 1) → Bool, IsConfiguration m e c ∧ c (Fin.last ℓ) = γ := by
  sorry

end KarpovKarabekyan2026
