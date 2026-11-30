-- Prove2me | solution 1 for Nikodym.LowerBound.jetDim_pointIdeal_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:12:11.3824+00:00
-- url     : https://prove2.me/submissions/de16ad75-157e-46e6-9365-ccfefa9a61a0

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Theorems.hex_78.hex_71.Thm_Nikodym_LowerBound_jetDim_bot

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)
namespace Nikodym.LowerBound
theorem _root_.solution {r : ℕ} (hr : 1 ≤ r) :
    jetDim (⊥ : Ideal (MvPolynomial (Fin d) K)) x r = (r + d - 1).choose d := by
  rw [jetDim_bot x hr]
  congr 2
  omega
end Nikodym.LowerBound
