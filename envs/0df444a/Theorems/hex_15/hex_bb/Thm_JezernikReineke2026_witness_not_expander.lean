-- Prove2me | Theorems.hex_15.hex_bb.Thm_JezernikReineke2026_witness_not_expander
-- name    : JezernikReineke2026.witness_not_expander
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:00:49.868117+00:00
-- url     : https://prove2.me/theorems/15bb8388-0174-557d-a108-eac02bc0f756
-- title:
--   Section 3.4: a witness shows failure of optimal expansion
-- statement:
--   For k = 2, n = 2 F_{2j}: if some subspace W of dimension d + r has dim L_W >= d, then the pair is not an eps_opt-expander.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem witness_not_expander {F : Type*} [Field F] [Fintype F] [DecidableEq F] (j : ℕ) (hj : 1 ≤ j)
    (T : Fin 2 → Matrix (Fin (2 * Nat.fib (2 * j))) (Fin (2 * Nat.fib (2 * j))) F)
    (hW : ∃ W : Submodule F (Fin (2 * Nat.fib (2 * j)) → F),
      finrank F W = Nat.fib (2 * j) + Nat.fib (2 * j - 2) ∧
        Nat.fib (2 * j) ≤ finrank F (LW F T W)) :
    ¬ IsExpander F T (epsOpt 2) := by
  sorry

end JezernikReineke2026
