-- Prove2me | solution 1 for PrimeEndings.square_not_prime
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T06:06:49.068301+00:00
-- url     : https://prove2.me/submissions/183f24c4-fc58-4c12-95df-f8689c839114

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib
set_option autoImplicit false

open PrimeEndings

namespace PrimeEndings

theorem square_not_prime_core (p : ℕ) (hp : p.Prime) : ¬ (p * p).Prime := by
  intro h
  rcases h.eq_one_or_self_of_dvd p (Dvd.intro p rfl) with h1 | h1
  · exact hp.one_lt.ne' h1
  · have := hp.one_lt
    nlinarith

end PrimeEndings

open PrimeEndings in
theorem solution (p : ℕ) (hp : p.Prime) : ¬ (p * p).Prime := by
  first
  | exact PrimeEndings.square_not_prime_core p hp
