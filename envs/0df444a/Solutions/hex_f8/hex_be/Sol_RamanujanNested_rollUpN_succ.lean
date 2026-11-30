-- Prove2me | solution 1 for RamanujanNested.rollUpN_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:53:37.6512+00:00
-- url     : https://prove2.me/submissions/03a57d35-320f-4e52-8a4f-920914e3cd39

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (n : ℕ) (a : ℕ → ℝ) (T : ℝ) (k : ℕ) :
    rollUpN n a T (k + 1) =
      (1 + a 1 * rollUpN n (fun j => a (j + 1)) T k) ^ (1 / (n : ℝ)) := rfl
end RamanujanNested
