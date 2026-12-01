-- Prove2me | solution 1 for SixFlow.MG.Conn.mono_edges
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:01:16.694386+00:00
-- url     : https://prove2.me/submissions/bc00fa51-9068-4708-b677-6fa234aebe6e

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_65.hex_5f.Thm_SixFlow_MG_shadow_mono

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
theorem _root_.solution {Q Q' : Finset E} {W : Finset V} (h : M.Conn Q W) (hQ : Q ⊆ Q')
    (hQ' : Q' ⊆ M.ins W) : M.Conn Q' W :=
  ⟨hQ', fun a ha b hb => (h.2 a ha b hb).mono (shadow_mono hQ)⟩
end Conn
end SixFlow.MG
