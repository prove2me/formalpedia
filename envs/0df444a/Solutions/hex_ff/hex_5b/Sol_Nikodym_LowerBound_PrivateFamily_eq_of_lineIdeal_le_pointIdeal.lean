-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.eq_of_lineIdeal_le_pointIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:43:40.247186+00:00
-- url     : https://prove2.me/submissions/3a7d3ac0-c0f7-48ff-8371-8e205c54aa74

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Theorems.hex_65.hex_ae.Thm_Nikodym_LowerBound_PrivateFamily_eq_of_mem_line
import Theorems.hex_a2.hex_9e.Thm_Nikodym_LowerBound_exists_eq_add_smul_of_lineIdeal_liftPt_le


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
variable [Algebra F K]
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution {e f : E}
    (h : P.lineIdeal (K := K) e ≤ pointIdeal (liftPt (P.b f))) : f = e :=
  P.eq_of_mem_line (exists_eq_add_smul_of_lineIdeal_liftPt_le (P.v_ne_zero e) h)
end Nikodym.LowerBound.PrivateFamily
