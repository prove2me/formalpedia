-- Prove2me | Theorems.hex_1e.hex_d2.Thm_Gratzer2026_main_eq_iff
-- name    : Gratzer2026.main_eq_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:23:52.193472+00:00
-- url     : https://prove2.me/theorems/1ed2505f-ecda-5793-ac9d-4350693ba69b
-- title:
--   Main Theorem: $\mathrm{cd}(L)=\mathrm{cd}(S)$ iff new elements are comparable with everything
-- statement:
--   For a nonempty sublattice $S$ of a finite lattice $L$: $\mathrm{cd}(L)=\mathrm{cd}(S)$ if and only if every element of $L-S$ is comparable with every element of $L$.
-- source:
--   G. Grätzer, Which finite lattice extensions preserve congruence density?, arXiv:2612.07935v1 (2026), Main Theorem

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

namespace Gratzer2026

theorem main_eq_iff {L : Type*} [Lattice L] [Fintype L] (S : Sublattice L) (hS : (S : Set L).Nonempty) :
    cd L = cd S ↔ ∀ x, x ∉ S → ∀ y : L, x ≤ y ∨ y ≤ x := by sorry

end Gratzer2026
