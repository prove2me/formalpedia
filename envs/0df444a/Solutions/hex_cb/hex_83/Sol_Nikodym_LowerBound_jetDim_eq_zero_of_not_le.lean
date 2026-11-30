-- Prove2me | solution 1 for Nikodym.LowerBound.jetDim_eq_zero_of_not_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:17:01.336133+00:00
-- url     : https://prove2.me/submissions/e5c4576a-eeaf-46af-b1ec-96da318336bc

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Theorems.hex_43.hex_2a.Thm_Nikodym_LowerBound_jetSpace_subsingleton_of_not_le

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)
namespace Nikodym.LowerBound
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)} {x : Fin d → K}
    (h : ¬ I ≤ pointIdeal x) (r : ℕ) : jetDim I x r = 0 :=
  haveI := jetSpace_subsingleton_of_not_le h r
  Module.finrank_zero_of_subsingleton
end Nikodym.LowerBound
