-- Prove2me | Theorems.hex_28.hex_1d.Thm_RoulletRioul2026_prop_sym
-- name    : RoulletRioul2026.prop_sym
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T17:17:23.113587+00:00
-- url     : https://prove2.me/theorems/281d349f-cccd-5544-a2a9-04f81d07c172
-- title:
--   Proposition 1: symmetry of minimizers
-- statement:
--   Near uniformity, every minimizing pair is symmetric up to a circular translation: P(c + j) = P(c - j), Q(d + j) = Q(d - j).
-- source:
--   A. Roullet and O. Rioul, A Disproof of the Jog-Anantharam Conjecture on Mrs. Gerber's Lemma, arXiv:2612.21934 (2026), Proposition 1

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

namespace RoulletRioul2026

open Real Set Filter Topology

theorem prop_sym :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ Ioo (log 3 - ε₀) (log 3), ∀ y ∈ Ioo (log 3 - ε₀) (log 3),
      ∀ P ∈ stdSimplex ℝ (ZMod 3), ∀ Q ∈ stdSimplex ℝ (ZMod 3),
        ent P = x → ent Q = y → ent (conv P Q) = minOutEnt (ZMod 3) x y →
        (∃ c : ZMod 3, ∀ j, P (c + j) = P (c - j)) ∧ (∃ d : ZMod 3, ∀ j, Q (d + j) = Q (d - j)) := by
  sorry

end RoulletRioul2026
