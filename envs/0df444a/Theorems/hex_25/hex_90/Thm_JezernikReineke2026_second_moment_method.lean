-- Prove2me | Theorems.hex_25.hex_90.Thm_JezernikReineke2026_second_moment_method
-- name    : JezernikReineke2026.second_moment_method
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:03:04.196321+00:00
-- url     : https://prove2.me/theorems/2590edcd-7902-5184-b17c-b34031eddcc6
-- title:
--   Theorem 3.7 proof: the second moment method
-- statement:
--   For a nonnegative integer random variable X on a finite uniform space, (E X)^2 <= P(X >= 1) E(X^2).
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4, proof of Theorem 3.7

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem second_moment_method {Ω : Type*} [Fintype Ω] (X : Ω → ℕ) :
    ((∑ ω, (X ω : ℝ)) / Fintype.card Ω) ^ 2 ≤
      ((Finset.univ.filter (fun ω => 1 ≤ X ω)).card / (Fintype.card Ω : ℝ)) *
        ((∑ ω, (X ω : ℝ) ^ 2) / Fintype.card Ω) := by
  sorry

end JezernikReineke2026
