-- Prove2me | solution 1 for SixFlow.MG.Conn.singleton_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:58:56.329022+00:00
-- url     : https://prove2.me/submissions/2801adb4-c107-4565-bbc9-721e8927a080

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
namespace Conn
theorem _root_.solution (x : V) : M.Conn (∅ : Finset E) {x} := by
  refine ⟨empty_subset _, fun a ha b hb => ?_⟩
  rw [mem_singleton] at ha hb
  rw [ha, hb]
end Conn
end SixFlow.MG
