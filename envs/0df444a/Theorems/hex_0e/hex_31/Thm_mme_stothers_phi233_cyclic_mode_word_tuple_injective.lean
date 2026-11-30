-- Prove2me | Theorems.hex_0e.hex_31.Thm_mme_stothers_phi233_cyclic_mode_word_tuple_injective
-- name    : mme_stothers_phi233_cyclic_mode_word_tuple_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-02T23:32:26.49771+00:00
-- url     : https://prove2.me/theorems/0e31728b-084f-4877-b905-806e1683f2c8
-- title:
--   The three cyclic mode words determine a Phi233 ambient edge
-- statement:
--   The ordered triple of cyclic mode vertices uniquely determines a Phi233 ambient edge. Equivalently, any two distinct ambient edges differ in at least one mode vertex. This selects the differing hash equation used to bound every non-diagonal collision pair.
-- source:
--   A. M. Davie and A. J. Stothers, Improved Bound for Complexity of Matrix Multiplication (2013), Section 5, pp. 365-367; cyclic Phi233 incidence structure.

import Mathlib.Tactic
import Definitions.hex_76.hex_07.Def_mme_stothers_phi233_cyclic_ambient_data

set_option autoImplicit false

theorem mme_stothers_phi233_cyclic_mode_word_tuple_injective :
    ∀ {N alpha beta gamma delta : ℕ},
      Function.Injective
        (MME.StothersFourth.Phi233.cyclicModeWord
          (N := N) (alpha := alpha) (beta := beta)
          (gamma := gamma) (delta := delta)) := by
  sorry
