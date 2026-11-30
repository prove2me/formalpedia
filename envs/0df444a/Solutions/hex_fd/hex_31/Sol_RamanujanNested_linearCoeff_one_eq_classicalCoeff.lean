-- Prove2me | solution 1 for RamanujanNested.linearCoeff_one_eq_classicalCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:55:17.502962+00:00
-- url     : https://prove2.me/submissions/a7cf7730-3dd2-42ef-b7c4-ff4ee6a13c0a

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (N : ℝ) :
    linearCoeff 1 N = classicalCoeff N := by
  funext k
  unfold linearCoeff classicalCoeff
  ring
end RamanujanNested
