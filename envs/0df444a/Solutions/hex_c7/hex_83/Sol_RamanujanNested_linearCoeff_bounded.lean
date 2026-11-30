-- Prove2me | solution 1 for RamanujanNested.linearCoeff_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:59:24.843403+00:00
-- url     : https://prove2.me/submissions/ef9b007b-fad9-48c3-803e-20ef6caacc73

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Theorems.hex_2f.hex_e1.Thm_RamanujanNested_rollUp_linearCoeff_bounded

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {m N : ℝ} (hm : 1 ≤ m) (hN : 2 * m ≤ N) (d : ℕ) :
    0 ≤ truncRadical (linearCoeff m N) d ∧ truncRadical (linearCoeff m N) d ≤ N :=
  rollUp_linearCoeff_bounded d m N 1 hm hN (by norm_num) (by linarith)
end RamanujanNested
