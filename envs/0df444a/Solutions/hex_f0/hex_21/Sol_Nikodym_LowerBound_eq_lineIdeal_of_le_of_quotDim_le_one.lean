-- Prove2me | solution 1 for Nikodym.LowerBound.eq_lineIdeal_of_le_of_quotDim_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:04:49.486281+00:00
-- url     : https://prove2.me/submissions/5f7687f9-a433-4875-a02e-40e39b92e225

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_4a.hex_6d.Thm_Nikodym_LowerBound_quotDim_lineIdeal
import Theorems.hex_6d.hex_dd.Thm_Nikodym_LowerBound_quotDim_lt_of_lt
import Theorems.hex_8a.hex_5b.Thm_Nikodym_LowerBound_lineIdeal_isPrime


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)} [I.IsPrime]
    (hI : quotDim I ≤ 1) {b v : Fin d → K} (hv : v ≠ 0) (hle : I ≤ lineIdeal b v) :
    I = lineIdeal b v := by
  by_contra hne
  haveI := lineIdeal_isPrime b v
  have h := quotDim_lt_of_lt (lt_of_le_of_ne hle hne)
  rw [quotDim_lineIdeal b hv] at h
  omega
end Nikodym.LowerBound
