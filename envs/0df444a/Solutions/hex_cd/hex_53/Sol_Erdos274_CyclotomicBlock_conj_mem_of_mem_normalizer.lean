-- Prove2me | solution 1 for Erdos274.CyclotomicBlock.conj_mem_of_mem_normalizer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:04.592186+00:00
-- url     : https://prove2.me/submissions/385f6cd9-4892-47e5-9367-ff3d555eee67

module
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Field.ZMod
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.CyclotomicBlock
open MulAction
open scoped Pointwise
universe u
variable {H : Type u} [Group H]
namespace Erdos274.CyclotomicBlock
theorem _root_.solution {X : Subgroup H} {x y : H}
    (hx : x ∈ Subgroup.normalizer (X : Set H)) (hy : y ∈ X) : x * y * x⁻¹ ∈ X :=
  (Subgroup.mem_normalizer_iff.mp hx y).mp hy
end Erdos274.CyclotomicBlock
