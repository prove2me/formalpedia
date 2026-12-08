-- Prove2me | solution 3 for BalanceSpecification.FiveSymbol.markerRight_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:57.185002+00:00
-- url     : https://prove2.me/submissions/fd7ee327-c014-463c-8dde-dfdc8fbfd347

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold markerRight; try unfold length_markerRight; try unfold omega; first | rfl | omega | ring | norm_num | simp_all | grind)
