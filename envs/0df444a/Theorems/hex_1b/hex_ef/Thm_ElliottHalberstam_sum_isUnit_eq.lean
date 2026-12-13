-- Prove2me | Theorems.hex_1b.hex_ef.Thm_ElliottHalberstam_sum_isUnit_eq
-- name    : ElliottHalberstam.sum_isUnit_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:51:03.43646+00:00
-- url     : https://prove2.me/theorems/1beff7de-56f4-5cd3-b1f1-d187e2ab923b
-- title:
--   Sums over units of ZMod q as sums over coprime residues
-- statement:
--   For $q \in \mathbb N$ and any $g : \mathbb Z/q\mathbb Z \to \mathbb R$,
--   $$\sum_{j \in (\mathbb Z/q\mathbb Z)^\times} g(j) = \sum_{0 \le b < q,\ (b, q) = 1} g(b \bmod q).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/LargeSieveCharacters.lean#L239-L251

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.sum_isUnit_eq (g : ZMod q → ℝ) :
    ∑ j : ZMod q with IsUnit j, g j = ∑ b ∈ range q with Nat.Coprime b q, g (b : ZMod q) := by sorry
