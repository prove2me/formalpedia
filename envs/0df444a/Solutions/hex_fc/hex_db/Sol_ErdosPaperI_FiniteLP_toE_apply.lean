-- Prove2me | solution 1 for ErdosPaperI.FiniteLP.toE_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:42:46.451252+00:00
-- url     : https://prove2.me/submissions/d64ee3a8-6391-4480-83f7-2ba71f604006

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators InnerProductSpace
open Finset
open FiniteLP
namespace FiniteLP
theorem _root_.solution {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) : toE f i = f i := rfl
end FiniteLP
