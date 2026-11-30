-- Prove2me | solution 2 for Nikodym.LowerBound.eventuallyEq_nat_unique
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T16:10:40.61129+00:00
-- url     : https://prove2.me/submissions/ac10a702-3ad6-4bf8-9cfd-314326e1b18c

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem solution {p q : Polynomial ℚ}
    (h : ∀ᶠ t : ℕ in atTop, p.eval (t : ℚ) = q.eval (t : ℚ)) : p = q := by
  have hinf : {x : ℚ | p.eval x = q.eval x}.Infinite := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt B
    have := hB (show ((max n N : ℕ) : ℚ) ∈ {x : ℚ | p.eval x = q.eval x} from hN _ (le_max_right _ _))
    have : (n : ℚ) ≤ ((max n N : ℕ) : ℚ) := by exact_mod_cast le_max_left _ _
    linarith
  exact Polynomial.eq_of_infinite_eval_eq p q hinf

