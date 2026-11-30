-- Prove2me | solution 1 for Erdos274.exists_minimal_normal_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:42.904712+00:00
-- url     : https://prove2.me/submissions/0009ae8f-1fe1-4c7b-a6ed-194a4af417a1

module
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Order.Preorder.Finite
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal

set_option autoImplicit true
@[expose] public section
public section
open scoped IsMulCommutative
open Erdos274
namespace Erdos274
theorem _root_.solution (L : Type*) [Group L] [Finite L] [Nontrivial L] :
    ∃ M : Subgroup L, M.Normal ∧ M ≠ ⊥ ∧
      ∀ N : Subgroup L, N.Normal → N ≠ ⊥ → N ≤ M → N = M := by
  have : Finite (Subgroup L) :=
    Finite.of_injective (fun H : Subgroup L => (H : Set L)) SetLike.coe_injective
  have htop : (⊤ : Subgroup L).Normal ∧ (⊤ : Subgroup L) ≠ ⊥ := by
    refine ⟨inferInstance, fun h => ?_⟩
    obtain ⟨g, hg⟩ := exists_ne (1 : L)
    exact hg (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top g))
  obtain ⟨M, -, hM⟩ := Finite.exists_le_minimal
    (p := fun N : Subgroup L => N.Normal ∧ N ≠ ⊥) (a := (⊤ : Subgroup L)) htop
  exact ⟨M, hM.1.1, hM.1.2, fun N hN hNne hNle => hM.eq_of_le ⟨hN, hNne⟩ hNle⟩
end Erdos274
