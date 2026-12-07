-- Prove2me | solution 2 for BalanceSpecification.FiveSymbol.markerRight_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:32.691998+00:00
-- url     : https://prove2.me/submissions/7c0ab654-183f-46ab-869c-aee5832427c5

module
public import Definitions.hex_02.hex_34.Def_BalanceSpecificaton_Shortlex
public import Definitions.hex_cb.hex_6f.Def_BalanceSpecificaton_Forbidden
public import Definitions.hex_e5.hex_39.Def_BalanceSpecificaton_Synchronization
public import Mathlib.Tactic
public import Definitions.hex_11.hex_8e.Def_BalanceSpecificaton_FiveSymbol
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification BalanceSpecification.FiveSymbol
theorem solution (j : ℕ) :
    (markerRight j)[0]'(by rw [length_markerRight]; omega) = 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
