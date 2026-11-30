-- Prove2me | solution 1 for Combinatorics.Line.exists_of_density_card_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:08.56771+00:00
-- url     : https://prove2.me/submissions/f1313460-bcf5-4156-8138-bb76e9efdc0a

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
public import Theorems.hex_78.hex_a8.Thm_DensityHalesJewett_prefixCoordinateSubspace_apply
public import Theorems.hex_9d.hex_e7.Thm_DensityHalesJewett_density_hales_jewett_fin
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber


attribute [local simp] DensityHalesJewett.prefixCoordinateSubspace_apply

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open Combinatorics Combinatorics.Line
namespace Combinatorics.Line
theorem _root_.solution (α : Type*) [Fintype α]
    (hα : 2 ≤ Fintype.card α) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : DensityHalesJewett.Subspace.densityOneBound (Fintype.card α) δ ≤ n)
    (A : Finset (Fin n → α)) (hAδ : δ * (Fintype.card α : ℝ) ^ n ≤ #A) :
    ∃ l : Line α (Fin n), ∀ x : α, l x ∈ A := by
  classical
  let e := Fintype.equivFin α
  let wordEquiv : (Fin n → α) ≃ (Fin n → Fin (Fintype.card α)) :=
    (Equiv.refl (Fin n)).arrowCongr e
  let B := A.map wordEquiv.toEmbedding
  have hB : δ * (Fintype.card α : ℝ) ^ n ≤ #B := by
    simpa only [B, Finset.card_map] using hAδ
  obtain ⟨l, hl⟩ := DensityHalesJewett.Subspace.densityOneBound_spec
    (DensityHalesJewett.density_hales_jewett_fin (Fintype.card α) hα)
    δ hδ n hn B hB
  refine ⟨l.map e.symm, ?_⟩
  intro x
  specialize hl (e x)
  rw [Finset.mem_map_equiv] at hl
  change (e.symm ∘ l (e x)) ∈ A at hl
  rwa [← e.symm_apply_apply x, Combinatorics.Line.map_apply]
end Combinatorics.Line
