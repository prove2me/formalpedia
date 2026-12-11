-- Prove2me | Theorems.hex_41.hex_f6.Thm_CardinCollinsNagatsu2026_disjoint_blocks_eq_H
-- name    : CardinCollinsNagatsu2026.disjoint_blocks_eq_H
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:24:18.611434+00:00
-- url     : https://prove2.me/theorems/41f67437-e7c2-5f24-a50d-813d0841be47
-- title:
--   Vertex-disjoint matching blocks give H_N(0; q_1,...,q_T)
-- statement:
--   If every block E_t is a matching and different blocks share no row and no column, then E prod_t [Z_t] = H_N(0; |E_1|,...,|E_T|).
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 5.1 (Pairwise vertex-disjoint monomial blocks)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem disjoint_blocks_eq_H {N T : ℕ} (E : Fin T → Finset (Fin N × Fin N))
    (hm : ∀ t, IsMatching (E t))
    (hd : ∀ t t', t ≠ t' → ∀ e ∈ E t, ∀ e' ∈ E t', e.1 ≠ e'.1 ∧ e.2 ≠ e'.2) :
    permExp N (fun g => ∏ t, centered N (monomial (E t)) g) =
      Hfun N 0 (fun t => (E t).card) := by sorry

end CardinCollinsNagatsu2026
