-- Prove2me | solution 1 for SYK.length_orderedIndices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:56:46.651897+00:00
-- url     : https://prove2.me/submissions/42dd7855-26da-49ab-b939-b27a5ead5b26

module
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Definitions.hex_d7.hex_52.Def_SYK_Model_Definitions

set_option autoImplicit true
@[expose] public section
public section
open SYK
namespace SYK
theorem _root_.solution {N q : ℕ} (s : InteractionIndex N q) :
    (orderedIndices s).length = q := by
  simp [orderedIndices, s.2]
end SYK
