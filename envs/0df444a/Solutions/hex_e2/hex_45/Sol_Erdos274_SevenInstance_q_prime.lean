-- Prove2me | solution 1 for Erdos274.SevenInstance.q_prime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:28.859015+00:00
-- url     : https://prove2.me/submissions/0da7c8b5-e2ba-40b2-9f97-6008c96ecb8e

module
public import Definitions.hex_5a.hex_52.Def_Erdos274_KnownCases_Solvable_SevenClosure
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenInstance
open Set ExpWeight ApexCharging SevenClosure DivisorWeight
open scoped ENNReal NNReal
namespace Erdos274.SevenInstance
theorem _root_.solution (k : Fin 4) : (q k).Prime := by
  fin_cases k <;> norm_num [q]
end Erdos274.SevenInstance
