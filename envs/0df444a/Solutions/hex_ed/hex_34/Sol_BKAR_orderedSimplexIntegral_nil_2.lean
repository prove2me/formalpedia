-- Prove2me | solution 2 for BKAR.orderedSimplexIntegral_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:40.446022+00:00
-- url     : https://prove2.me/submissions/4483f611-9e76-4f52-893b-d0a92922bb81

import Mathlib
import Definitions.hex_ba.hex_ca.Def_BKAR_OrderedForest
import Definitions.hex_d6.hex_33.Def_BKAR_OrderedSimplex
set_option autoImplicit false
noncomputable section
open BKAR
variable {V : Type*} [DecidableEq V]
theorem solution (f : List ℝ → ℝ) :
    orderedSimplexIntegral ([] : List (Edge V)) f = f [] := by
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
  | (try unfold Edge; first | rfl | simp_all | ring | omega | grind | aesop)
