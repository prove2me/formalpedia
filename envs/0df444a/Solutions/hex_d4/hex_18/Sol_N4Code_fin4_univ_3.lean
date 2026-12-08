-- Prove2me | solution 3 for N4Code.fin4_univ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:06:01.681486+00:00
-- url     : https://prove2.me/submissions/6ae1d196-2f8b-4889-a626-afd24acc4d77

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
theorem solution : (Finset.univ : Finset (Fin 4)) =
    {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold decide; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
