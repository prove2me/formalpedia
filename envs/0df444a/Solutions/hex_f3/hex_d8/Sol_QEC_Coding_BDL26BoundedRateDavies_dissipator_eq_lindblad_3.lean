-- Prove2me | solution 3 for QEC.Coding.BDL26BoundedRateDavies.dissipator_eq_lindblad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:53.044613+00:00
-- url     : https://prove2.me/submissions/6eb221be-230f-48ca-947c-53ef716b2592

import Definitions.hex_e3.hex_e5.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_DaviesLocality
import Definitions.hex_17.hex_f8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BoundedRateDavies
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26BoundedRateDavies
open Classical BDL26FiniteTannerSquare BDL26CSSHamiltonian BDL26CSSDaviesLocality
open Semantics Semantics.Davies
open scoped BigOperators
variable (S : OddScale) (n : Nat)
theorem solution
    (rate : CouplingIndex S n → BDL26CSSDaviesLocality.Frequency S n → ℝ) :
    dissipator S n rate = lindbladDissipator (jump S n rate) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold dissipator; try unfold rate; try unfold lindbladDissipator; first | rfl | ring | abel | norm_num | simp_all | grind)
