-- Prove2me | solution 1 for Parikh.witnessExpression_regular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T09:54:09.04728+00:00
-- url     : https://prove2.me/submissions/cb5a99e6-bbd0-410c-b9b5-37744f90d128

module
public import Definitions.hex_4d.hex_5c.Def_LeanPool_Parikh_Counting
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Computability.DFA
public import Definitions.hex_22.hex_4b.Def_LeanPool_Parikh_DFAGrammar
public import Definitions.hex_14.hex_6f.Def_LeanPool_Parikh_GrammarImage
public import Definitions.hex_44.hex_75.Def_LeanPool_Parikh_WordBlockAutomata
public import Definitions.hex_e5.hex_80.Def_LeanPool_Parikh_RegularRealization
public import Theorems.hex_91.hex_78.Thm_Parikh_componentExpression_regular
public import Theorems.hex_15.hex_cb.Thm_Parikh_isRegular_zero


set_option autoImplicit true
@[expose] public section
public section
open scoped Computability Pointwise
open Parikh
variable {T : Type*}
namespace Parikh
theorem _root_.solution (alphabet : AlphabetOrder T) (W : Witness T) :
    (witnessExpression alphabet W).matches'.IsRegular := by
  induction W with
  | nil => exact isRegular_zero
  | cons c W ih =>
    exact (componentExpression_regular alphabet c).add ih
end Parikh
