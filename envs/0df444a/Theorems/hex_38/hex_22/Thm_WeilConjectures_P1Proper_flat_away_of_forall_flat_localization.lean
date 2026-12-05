-- Prove2me | Theorems.hex_38.hex_22.Thm_WeilConjectures_P1Proper_flat_away_of_forall_flat_localization
-- name    : WeilConjectures.P1Proper.flat_away_of_forall_flat_localization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:35:45.1185+00:00
-- url     : https://prove2.me/theorems/3822090f-1946-50e4-b9a6-9ea691b209b2
-- title:
--   Flatness of a localization at an element from flatness at the primes it avoids
-- statement:
--   Let $B\to C$ be a map of commutative rings and $s\in C$. If $C_{\mathfrak q}$ is flat over $B$ for every prime $\mathfrak q$ of $C$ not containing $s$, then $C[1/s]$ is flat over $B$.
-- source:
--   Auxiliary lemma of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits TensorProduct
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]

theorem WeilConjectures.P1Proper.flat_away_of_forall_flat_localization (s : C)
    (H : ∀ Q : PrimeSpectrum C, s ∉ Q.asIdeal → Module.Flat B (Localization.AtPrime Q.asIdeal)) :
    Module.Flat B (Localization.Away s) := by sorry
