-- Prove2me | solution 1 for UnconditionalPebbling.prop_4_2_monotone_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:01:00.364036+00:00
-- url     : https://prove2.me/submissions/34422925-bc72-4322-a04c-51888581acc5

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_6c.hex_9e.Thm_UnconditionalPebbling_prop_4_2_monotone_invariant_step

open UnconditionalPebbling

theorem solution {n : Nat} {G : SimpleGraph n}
    (I : Nat → Bool) (hind : ∀ u v, u < n → v < n → G.adj u v → I u = true → I v = false)
    {c c' : Config} (hr : PebReach G c c') :
    indepWeight n I c' + 3 * evenInI n I c' ≤ indepWeight n I c + 3 * evenInI n I c := by
  induction hr with
  | refl _ => exact Nat.le_refl _
  | step hs _ ih =>
    exact Nat.le_trans ih (prop_4_2_monotone_invariant_step I hind hs)
