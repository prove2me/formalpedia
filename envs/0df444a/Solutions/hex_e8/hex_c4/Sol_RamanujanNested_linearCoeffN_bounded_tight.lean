-- Prove2me | solution 1 for RamanujanNested.linearCoeffN_bounded_tight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:26:56.672752+00:00
-- url     : https://prove2.me/submissions/b0f14755-1f14-4a88-9871-f399e8a90523

module
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_2b.hex_ad.Def_RamanujanNested_LinearChainTightNthRoot
public import Theorems.hex_46.hex_e8.Thm_RamanujanNested_rollUpN_linearCoeff_bounded_tight
public import Theorems.hex_4a.hex_43.Thm_RamanujanNested_tightShift_seed_le


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {m N : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hN : 2 * m ≤ N) (d : ℕ) :
    0 ≤ rollUpN n (linearCoeff m N) 1 d ∧
      rollUpN n (linearCoeff m N) 1 d ≤ N + tightShift m :=
  rollUpN_linearCoeff_bounded_tight n hn d m N 1 hm hm1 hN (by norm_num)
    (by linarith [tightShift_seed_le hm hm1])
end RamanujanNested
