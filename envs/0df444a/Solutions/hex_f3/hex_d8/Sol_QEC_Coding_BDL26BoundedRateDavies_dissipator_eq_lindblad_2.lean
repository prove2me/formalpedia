-- Prove2me | solution 2 for QEC.Coding.BDL26BoundedRateDavies.dissipator_eq_lindblad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:55:18.590513+00:00
-- url     : https://prove2.me/submissions/3d1df0db-9786-42cc-a093-6593b3ecc79d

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
  first | rfl | exact Iff.rfl | (ext; rfl)
