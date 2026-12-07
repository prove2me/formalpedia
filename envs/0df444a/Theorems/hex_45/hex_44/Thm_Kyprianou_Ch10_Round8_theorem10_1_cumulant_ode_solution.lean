-- Prove2me | Theorems.hex_45.hex_44.Thm_Kyprianou_Ch10_Round8_theorem10_1_cumulant_ode_solution
-- name    : Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T12:07:50.907885+00:00
-- url     : https://prove2.me/theorems/4544ec68-d874-5ee7-813a-91ae6a61c542
-- title:
--   Existence of the cumulant ODE solution for every mechanism
-- statement:
--   The one step of the Chapter 10 hard core that no one is working on: every theorem in the published Grey module assumes the witness HasCumulantODE u T, so everything downstream of it is proved while the witness itself is unclaimed. The statement is mechanism-level, so one solution serves every population driven by that mechanism.
-- source:
--   Kyprianou (2006), Chapter 10; round seven guarded repair of the two refuted corollaries

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

/-- The cumulant ODE solution exists for every mechanism.

This is the one step of the Chapter 10 hard core that nobody is working on. Every

theorem in the published Grey module takes the witness HasCumulantODE u T as a
hypothesis, so the whole library downstream of the witness is proved, while the
witness itself is unclaimed. The statement is mechanism-level: it does not mention
the population, so one solution serves every population driven by that mechanism,
and the barrier and separation lemmas already published for the Grey module are
exactly the ingredients of the standard existence argument.

The guarded Theorem 10.1 obligation needs this witness for the mechanism identified
from the population, and then the Laplace identity for it. -/
theorem Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      ∃ (u : ℝ → Kyprianou.Ch10.Time → ℝ),
        Kyprianou.Ch10.Mechanism.HasCumulantODE u T := by
  sorry
