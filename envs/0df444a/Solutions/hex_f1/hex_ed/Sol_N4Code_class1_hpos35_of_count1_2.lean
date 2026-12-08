-- Prove2me | solution 2 for N4Code.class1_hpos35_of_count1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:43:07.921204+00:00
-- url     : https://prove2.me/submissions/b6aec83b-9b59-4125-b439-357bc82ceca4

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
theorem solution {n : ℕ} (C : Code n)
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h65 : count C 6 < count C 5) :
    2 ≤ count C 3 + count C 5 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold count; first | tauto | simp_all | grind | aesop)
