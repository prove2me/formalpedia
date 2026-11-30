-- Prove2me | solution 1 for Nikodym.LowerBound.eventuallyEq_nat_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:43:20.64235+00:00
-- url     : https://prove2.me/submissions/59883340-bd49-410e-ab88-9f5da2038f97

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {p q : Polynomial ℚ}
    (h : ∀ᶠ t : ℕ in atTop, p.eval (t : ℚ) = q.eval (t : ℚ)) : p = q := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine Polynomial.eq_of_infinite_eval_eq p q ?_
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n + N : ℕ) : ℚ)) ?_ ?_
  · intro m n hmn
    have : ((m + N : ℕ) : ℚ) = ((n + N : ℕ) : ℚ) := hmn
    exact_mod_cast Nat.add_right_cancel (Nat.cast_injective this)
  · intro n
    exact hN (n + N) (Nat.le_add_left N n)
end Nikodym.LowerBound
