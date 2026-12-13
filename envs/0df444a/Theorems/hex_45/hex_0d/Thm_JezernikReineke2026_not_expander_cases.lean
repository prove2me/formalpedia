-- Prove2me | Theorems.hex_45.hex_0d.Thm_JezernikReineke2026_not_expander_cases
-- name    : JezernikReineke2026.not_expander_cases
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:01.205341+00:00
-- url     : https://prove2.me/theorems/450dd9c8-ce66-59ec-a393-c053ddb3fa55
-- title:
--   Section 3.4: failure of optimal expansion gives a witness or a smaller violating subspace
-- statement:
--   For k = 2, n = 2 F_{2j}: if the pair is not an eps_opt-expander, then either some U with dim U < d violates expansion, or there is a witness W of dimension d + r with dim L_W >= d.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem not_expander_cases {F : Type*} [Field F] [Fintype F] [DecidableEq F] (j : ℕ) (hj : 1 ≤ j)
    (T : Fin 2 → Matrix (Fin (2 * Nat.fib (2 * j))) (Fin (2 * Nat.fib (2 * j))) F)
    (h : ¬ IsExpander F T (epsOpt 2)) :
    (∃ U : Submodule F (Fin (2 * Nat.fib (2 * j)) → F), finrank F U < Nat.fib (2 * j) ∧
        (finrank F (expandSpan F T U) : ℝ) < (1 + epsOpt 2) * finrank F U) ∨
      ∃ W : Submodule F (Fin (2 * Nat.fib (2 * j)) → F),
        finrank F W = Nat.fib (2 * j) + Nat.fib (2 * j - 2) ∧
          Nat.fib (2 * j) ≤ finrank F (LW F T W) := by
  sorry

end JezernikReineke2026
