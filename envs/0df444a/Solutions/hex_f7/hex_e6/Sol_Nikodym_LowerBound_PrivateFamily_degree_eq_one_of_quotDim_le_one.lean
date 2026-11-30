-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.degree_eq_one_of_quotDim_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:08:36.072993+00:00
-- url     : https://prove2.me/submissions/423b7bec-cc29-4c89-8fc6-dcc35e64ade5

import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_15.hex_6c.Def_Nikodym_LowerBound_Counting_Curves
import Theorems.hex_c7.hex_29.Thm_Nikodym_LowerBound_PrivateFamily_eq_lineIdeal_of_quotDim_le_one
import Theorems.hex_44.hex_d9.Thm_Nikodym_LowerBound_degree_lineIdeal
import Theorems.hex_fe.hex_3c.Thm_Nikodym_LowerBound_liftPt_ne_zero


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Nikodym.LowerBound.PrivateFamily
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] {E : Type*} [Fintype E] [Algebra F K] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)} [I.IsPrime]
    (hdim : quotDim I ≤ 1) [Nonempty E] (hI : ∀ e, I ≤ P.lineIdeal (K := K) e) :
    degree I = 1 := by
  obtain ⟨e⟩ := ‹Nonempty E›
  rw [P.eq_lineIdeal_of_quotDim_le_one hdim e (hI e)]
  exact degree_lineIdeal _ (liftPt_ne_zero (P.v_ne_zero e))
end Nikodym.LowerBound.PrivateFamily
