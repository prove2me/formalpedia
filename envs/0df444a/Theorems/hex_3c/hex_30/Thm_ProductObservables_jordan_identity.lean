-- Prove2me | Theorems.hex_3c.hex_30.Thm_ProductObservables_jordan_identity
-- name    : ProductObservables.jordan_identity
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T18:08:35.819232+00:00
-- url     : https://prove2.me/theorems/3c304d20-d2bc-5faa-8e74-a8e0f187e604
-- title:
--   The Jordan identity
-- statement:
--   The Jordan identity (A∘B)∘(A∘A) = A∘(B∘(A∘A)), the substitute for associativity that makes the self-adjoint operators a Jordan algebra.
-- source:
--   https://assumptionsofphysics.org/problems/012-ProductOfObservables

import Mathlib
import Definitions.hex_c3.hex_23.Def_ProductObservables_Defs

namespace ProductObservables
variable {n : Type} [Fintype n] [DecidableEq n]
theorem jordan_identity (A B : Matrix n n ℂ) :
    jordanProduct (jordanProduct A B) (jordanProduct A A) =
      jordanProduct A (jordanProduct B (jordanProduct A A)) := by sorry
end ProductObservables
