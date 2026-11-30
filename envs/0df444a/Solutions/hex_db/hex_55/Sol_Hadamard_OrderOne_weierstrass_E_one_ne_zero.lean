-- Prove2me | solution 1 for Hadamard.OrderOne.weierstrass_E_one_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:42:21.75662+00:00
-- url     : https://prove2.me/submissions/6af7af1b-68d4-4b34-be22-151a2eecb72c

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
import Definitions.hex_6f.hex_14.Def_Hadamard_OrderOne_LogDeriv
import Theorems.hex_ac.hex_d8.Thm_Hadamard_OrderOne_weierstrass_E_one_eq_zero_iff
import Theorems.hex_56.hex_34.Thm_Hadamard_weierstrass_E_one_eq_zero_iff


set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution (w : ℂ) (hw : w ≠ 1) : weierstrass_E 1 w ≠ 0 := by
  intro h0
  exact hw ((weierstrass_E_one_eq_zero_iff w).1 h0)
end Hadamard.OrderOne
