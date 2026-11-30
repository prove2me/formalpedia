-- Prove2me | solution 1 for Nikodym.LowerBound.coe_quotDim
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:05:18.516324+00:00
-- url     : https://prove2.me/submissions/18e21983-1bc5-4516-838a-418ba73c4ff6

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_fc.hex_58.Thm_Nikodym_LowerBound_ringKrullDim_quotient_le_natCast
import Theorems.hex_5a.hex_fc.Thm_Nikodym_LowerBound_quotDim_of_ringKrullDim_eq

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (hI : I ≠ ⊤) :
    (quotDim I : WithBot ℕ∞) = ringKrullDim (MvPolynomial (Fin d) K ⧸ I) := by
  haveI : Nontrivial (MvPolynomial (Fin d) K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin d) K ⧸ I) :=
    ringKrullDim_nonneg_of_nontrivial
  have hd := ringKrullDim_quotient_le_natCast I
  obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot WithBot.zero_ne_bot h0)
  rw [← hx] at hd ⊢
  rw [← WithBot.coe_natCast, WithBot.coe_le_coe] at hd
  have hxtop : x ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top d) hd
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hxtop
  rw [quotDim_of_ringKrullDim_eq (I := I) (n := n) (by rw [← hx, WithBot.coe_natCast])]
  exact WithBot.coe_natCast n
end Nikodym.LowerBound
