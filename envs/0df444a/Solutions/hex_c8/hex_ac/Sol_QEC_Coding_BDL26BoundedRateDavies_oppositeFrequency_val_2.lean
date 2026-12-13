-- Prove2me | solution 2 for QEC.Coding.BDL26BoundedRateDavies.oppositeFrequency_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.64096+00:00
-- url     : https://prove2.me/submissions/31b9d9f2-7215-403e-83a4-44f4465a9c85

import Mathlib
import Definitions.hex_e3.hex_e5.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_DaviesLocality
import Definitions.hex_17.hex_f8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BoundedRateDavies
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26BoundedRateDavies
open Classical BDL26FiniteTannerSquare BDL26CSSHamiltonian BDL26CSSDaviesLocality
open Semantics Semantics.Davies
open scoped BigOperators
variable (S : OddScale) (n : Nat)
theorem solution (ω : BDL26CSSDaviesLocality.Frequency S n) :
    (oppositeFrequency S n ω).val = -ω.val := by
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
  | (try unfold oppositeFrequency; try unfold val; first | rfl | simp_all | ring | omega | grind | aesop)
