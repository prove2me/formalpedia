-- Prove2me | solution 1 for DensityHalesJewett.GrahamRothschild.exists_lines
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:37.575074+00:00
-- url     : https://prove2.me/submissions/afd4b257-2414-4cf3-ba5d-55946c8c31e7

module
public import Definitions.hex_66.hex_ac.Def_DensityHalesJewett_Canonization
public import Definitions.hex_fc.hex_23.Def_DensityHalesJewett_FiniteUnions
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Definitions.hex_3f.hex_1a.Def_DensityHalesJewett_GrahamRothschild
public import Theorems.hex_10.hex_1f.Thm_DensityHalesJewett_GrahamRothschild_sameSupport_wordMap_ofBlocks
public import Theorems.hex_dd.hex_a3.Thm_DensityHalesJewett_Canonization_exists_canonical_of_le
public import Theorems.hex_e6.hex_7c.Thm_DensityHalesJewett_FiniteUnions_exists_monochromaticUnions
public import Theorems.hex_e8.hex_78.Thm_DensityHalesJewett_Subspace_composeLine_idxFun
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_06.hex_03.Thm_DensityHalesJewett_Subspace_wordMap_compose
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber


section
@[expose] public section
open Finset
open Combinatorics
namespace DensityHalesJewett
namespace GrahamRothschild
open Subspace
variable {α ι C : Type*} [DecidableEq ι] {m n : ℕ}
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty}
  {hEE : ∀ i j, i ≠ j → Disjoint (E i) (E j)}
private lemma extend_idxFun [Nonempty C] (χ : Combinatorics.Line α (Fin n) → C)
    (l : Combinatorics.Line α (Fin n)) : extend χ l.idxFun = χ l :=
  dif_pos l.proper
end GrahamRothschild
end DensityHalesJewett
end
end

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.GrahamRothschild
open Subspace
variable {α ι C : Type*} [DecidableEq ι] {m n : ℕ}
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty}
  {hEE : ∀ i j, i ≠ j → Disjoint (E i) (E j)}
namespace DensityHalesJewett.GrahamRothschild
theorem _root_.solution (α : Type*) [Finite α] [Nonempty α] (C : Type*) [Finite C] [Nonempty C]
    (m : ℕ) : ∃ N : ℕ, ∀ n, N ≤ n → ∀ χ : Combinatorics.Line α (Fin n) → C,
      ∃ V : Combinatorics.Subspace (Fin m) α (Fin n),
        ∃ c, ∀ l : Combinatorics.Line α (Fin m), χ (composeLine V l) = c := by
  classical
  obtain ⟨L, hL⟩ := FiniteUnions.exists_monochromaticUnions C m
  obtain ⟨N, hN⟩ := Canonization.exists_canonical_of_le α C L
  refine ⟨N, ?_⟩
  intro n hn χ
  obtain ⟨V, hV⟩ := hN n hn (extend χ)
  obtain ⟨E, hE, hEE, c, hc⟩ := hL fun I ↦
    extend χ (wordMap V fun i ↦ if i ∈ I then none else some (Classical.arbitrary α))
  refine ⟨compose V (ofBlocks (Classical.arbitrary α) E hE hEE), c, ?_⟩
  intro l
  rw [← extend_idxFun χ, composeLine_idxFun, wordMap_compose,
    hV _ _ (sameSupport_wordMap_ofBlocks l.idxFun {j | l.idxFun j = none} fun j ↦ by simp)]
  apply hc
  obtain ⟨j, hj⟩ := l.proper
  exact ⟨j, by simpa using hj⟩
end DensityHalesJewett.GrahamRothschild
