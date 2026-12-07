-- Prove2me | solution 1 for TuzaStrongInduction.thm12_old_opp_subcase_2a
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:33:25.784789+00:00
-- url     : https://prove2.me/submissions/06d491c6-3673-4a5d-b980-b43d7e4f7bd7

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction in
theorem solution {V : Type}
    (ui xi yi z uj xj yj : V)
    (h_ui_xi : ui ≠ xi) (h_ui_yi : ui ≠ yi)
    (h_z_xi : z ≠ xi) (h_z_yi : z ≠ yi)
    (h_opp : sameEdge xi yi uj xj)
    (h_hit : sameEdge ui z uj yj) : False := by
  cases h_opp with
  | inl h1 =>
    cases h_hit with
    | inl h2 => exact h_ui_xi (h2.1.trans h1.1.symm)
    | inr h2 => exact h_z_xi (h2.2.trans h1.1.symm)
  | inr h1 =>
    cases h_hit with
    | inl h2 => exact h_ui_yi (h2.1.trans h1.2.symm)
    | inr h2 => exact h_z_yi (h2.2.trans h1.2.symm)
