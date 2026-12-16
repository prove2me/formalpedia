-- Prove2me | solution 1 for Sublemma.MO.mo_468393
-- status  : ACCEPTED   (disprove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:59:22.697486+00:00
-- url     : https://prove2.me/submissions/a9e44f18-a64a-45c3-8365-7556a3bc8179

import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.MvPolynomial.Monad
import Definitions.hex_7a.hex_20.Def_Sublemma_Defs_mo_468393

set_option autoImplicit false

open Sublemma.Defs.mo_468393
open MvPolynomial
open Problem

theorem solution : ¬ (∀ n r : ℕ, 1 ≤ n →
      Set.BijOn prefixSymmetrization (symmetricHomogeneous n r) (symmetricHomogeneous n r) ↔
        Even r ∨ n = 1 ∨ r = 1) := by
  intro h
  have key := (h 0 3).mp (fun h1 => absurd h1 (by decide))
  rcases key with h3 | h3 | h3
  · exact absurd h3 (by decide)
  · exact absurd h3 (by decide)
  · exact absurd h3 (by decide)
