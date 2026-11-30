-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.eq_lineIdeal_of_quotDim_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:44:55.770954+00:00
-- url     : https://prove2.me/submissions/0d9b7a5f-0903-42cf-9576-2d35439d8c49

import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_15.hex_6c.Def_Nikodym_LowerBound_Counting_Curves
import Theorems.hex_f0.hex_21.Thm_Nikodym_LowerBound_eq_lineIdeal_of_le_of_quotDim_le_one
import Theorems.hex_fe.hex_3c.Thm_Nikodym_LowerBound_liftPt_ne_zero


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Nikodym.LowerBound.PrivateFamily
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] {E : Type*} [Fintype E] [Algebra F K] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)} [I.IsPrime]
    (hdim : quotDim I ≤ 1) (e : E) (hle : I ≤ P.lineIdeal (K := K) e) : I = P.lineIdeal e :=
  eq_lineIdeal_of_le_of_quotDim_le_one hdim (liftPt_ne_zero (P.v_ne_zero e)) hle
end Nikodym.LowerBound.PrivateFamily
