-- Prove2me | solution 1 for PascalMinusOne.padicVal_choose_eq_carryCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T00:18:43.630426+00:00
-- url     : https://prove2.me/submissions/713b0561-52af-479a-a1d9-21082e8665b5

import Definitions.hex_13.hex_04.Def_PascalMinusOne_Basic
import Definitions.hex_93.hex_40.Def_PascalMinusOne_Digits
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Definitions.hex_06.hex_f6.Def_PascalMinusOne_Kummer
import Theorems.hex_22.hex_3f.Thm_PascalMinusOne_evenDigitSum_zero
import Theorems.hex_aa.hex_76.Thm_PascalMinusOne_mem_admissibleIndices_iff
import Theorems.hex_60.hex_ec.Thm_PascalMinusOne_oddDigitSum_zero
import Theorems.hex_f6.hex_93.Thm_PascalMinusOne_parityDigitSums_cons
import Theorems.hex_d7.hex_c2.Thm_PascalMinusOne_parityDigitSums_nil
attribute [local simp] PascalMinusOne.evenDigitSum_zero
attribute [local simp] PascalMinusOne.mem_admissibleIndices_iff
attribute [local simp] PascalMinusOne.oddDigitSum_zero
attribute [local simp] PascalMinusOne.parityDigitSums_cons
attribute [local simp] PascalMinusOne.parityDigitSums_nil



set_option autoImplicit true
open PascalMinusOne
namespace PascalMinusOne
theorem _root_.solution {p n k b : ℕ} [Fact p.Prime]
    (hkn : k ≤ n) (hnb : Nat.log p n < b) :
    padicValNat p (n.choose k) = carryCount p n k b := by
  simpa [carryCount, CarryAt] using (padicValNat_choose (p := p) (n := n) (k := k) (b := b) hkn hnb)
end PascalMinusOne
