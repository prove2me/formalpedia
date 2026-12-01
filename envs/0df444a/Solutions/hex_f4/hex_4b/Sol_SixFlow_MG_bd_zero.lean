-- Prove2me | solution 1 for SixFlow.MG.bd_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:57:11.035573+00:00
-- url     : https://prove2.me/submissions/2b885af1-5248-4bbc-bca1-fd2d12656a28

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}
namespace SixFlow.MG
theorem _root_.solution : M.bd (0 : E → A) = 0 := by
  funext v
  simp [bd]
end SixFlow.MG
