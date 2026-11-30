-- Prove2me | solution 1 for RamanujanNested.linearCoeffN_bounded_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:13:31.640779+00:00
-- url     : https://prove2.me/submissions/aef384a8-af9e-4f88-87b3-30f47d49859c

module
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_98.hex_65.Def_RamanujanNested_LinearChainGeneralNthRoot
public import Theorems.hex_5a.hex_3f.Thm_RamanujanNested_rollUpN_linearCoeff_bounded_general

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {m N : ℝ} (hm : 0 < m)
    (hN : 2 * m ≤ N) (d : ℕ) :
    0 ≤ rollUpN n (linearCoeff m N) 1 d ∧ rollUpN n (linearCoeff m N) 1 d ≤ N + 1 :=
  rollUpN_linearCoeff_bounded_general n hn d m N 1 hm hN (by norm_num) (by linarith)
end RamanujanNested
