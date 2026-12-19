-- Prove2me | Theorems.hex_44.hex_c8.Thm_mo_260730_v2
-- name    : mo_260730_v2
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-18T13:42:15.685952+00:00
-- url     : https://prove2.me/theorems/44c8a304-2b97-5c7c-8117-b072a227d52a
-- title:
--   mo:260730
-- statement:
--   Lean 4.33.1 formalization of mo:260730.
-- source:
--   mo-260730

import Mathlib
open MvPolynomial

theorem mo_260730_v2 : ¬ (∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3]
    (f : MvPolynomial (Fin 3) k), (∃ i, pderiv i f ≠ 0) →
    ∃ g : Polynomial k, g ≠ 0 ∧ ∀ a : Fin 3 → k,
      g.eval (eval a f) ≠ 0 → ∃ i, eval a (pderiv i f) ≠ 0) := by sorry
