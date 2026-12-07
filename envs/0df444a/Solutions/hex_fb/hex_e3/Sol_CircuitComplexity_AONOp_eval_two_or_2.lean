-- Prove2me | solution 2 for CircuitComplexity.AONOp.eval_two_or
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:38:03.995763+00:00
-- url     : https://prove2.me/submissions/c0c6b379-03f9-40a9-8eea-9521887ce0e0

module
public import Definitions.hex_71.hex_9b.Def_LeanPool_CircuitComplexity_Basic
public import Definitions.hex_cc.hex_28.Def_LeanPool_CircuitComplexity_AON_Defs
set_option autoImplicit true
@[expose] public section
public section
open CircuitComplexity
theorem solution (inputs : BitString 2) :
    AONOp.eval .or 2 inputs = (inputs 0 || inputs 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
