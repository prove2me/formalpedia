-- Prove2me | solution 3 for BKAR.orderedSimplexIntegral_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:49:55.977672+00:00
-- url     : https://prove2.me/submissions/49792a7d-93b6-40a5-96a2-a31c26339652

import Definitions.hex_ba.hex_ca.Def_BKAR_OrderedForest
import Definitions.hex_d6.hex_33.Def_BKAR_OrderedSimplex
set_option autoImplicit false
noncomputable section
open BKAR
variable {V : Type*} [DecidableEq V]
theorem solution (e : Edge V) (f : List ℝ → ℝ) :
    orderedSimplexIntegral [e] f = ∫ t in 0..(1 : ℝ), f [t] := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
