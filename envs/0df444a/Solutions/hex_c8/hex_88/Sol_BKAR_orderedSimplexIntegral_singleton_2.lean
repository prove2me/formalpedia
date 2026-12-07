-- Prove2me | solution 2 for BKAR.orderedSimplexIntegral_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:45:03.893833+00:00
-- url     : https://prove2.me/submissions/71831a98-75c6-482a-8f97-9f946a62ed6c

import Definitions.hex_ba.hex_ca.Def_BKAR_OrderedForest
import Definitions.hex_d6.hex_33.Def_BKAR_OrderedSimplex
set_option autoImplicit false
noncomputable section
open BKAR
variable {V : Type*} [DecidableEq V]
theorem solution (e : Edge V) (f : List ℝ → ℝ) :
    orderedSimplexIntegral [e] f = ∫ t in 0..(1 : ℝ), f [t] := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
