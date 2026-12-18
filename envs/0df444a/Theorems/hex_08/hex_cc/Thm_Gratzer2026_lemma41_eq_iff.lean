-- Prove2me | Theorems.hex_08.hex_cc.Thm_Gratzer2026_lemma41_eq_iff
-- name    : Gratzer2026.lemma41_eq_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:24:04.274901+00:00
-- url     : https://prove2.me/theorems/08cc0abf-1479-555b-bbed-5ffab2f2dfc9
-- title:
--   Lemma 4.1: one new element
-- statement:
--   If $T=L-\{c\}$ is a nonempty sublattice, then $\mathrm{cd}(L)=\mathrm{cd}(T)$ iff $c$ is comparable with every element of $L$.
-- source:
--   G. Grätzer, Which finite lattice extensions preserve congruence density?, arXiv:2612.07935v1 (2026), Lemma 4.1 (first sentence)

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

namespace Gratzer2026

theorem lemma41_eq_iff {L : Type*} [Lattice L] [Fintype L] (T : Sublattice L) (c : L) (hT : (T : Set L) = {c}ᶜ) (hne : (T : Set L).Nonempty) :
    cd L = cd T ↔ ∀ y : L, c ≤ y ∨ y ≤ c := by sorry

end Gratzer2026
