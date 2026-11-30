-- Prove2me | solution 1 for DensityHalesJewett.exists_dense_prefixCoordinateWord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:45.60179+00:00
-- url     : https://prove2.me/submissions/48e8b7ae-2911-457f-9c6c-57dc1c7bf834

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
public import Theorems.hex_78.hex_a8.Thm_DensityHalesJewett_prefixCoordinateSubspace_apply
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f5.hex_f5.Thm_DensityHalesJewett_average_density_fiber
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber


attribute [local simp] DensityHalesJewett.prefixCoordinateSubspace_apply

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k m n : ℕ} (hmn : m ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) :
    ∃ y : Fin (n - m) → Fin (k + 1),
      (A.dens : ℝ) ≤
        ((Finset.univ.filter fun x : Fin m → Fin (k + 1) ↦
          prefixCoordinateWord hmn x y ∈ A).dens : ℝ) := by
  let eCoord := (Equiv.sumComm (Fin (n - m)) (Fin m)).trans (prefixCoordinateEquiv hmn)
  let eWord := eCoord.arrowCongr (Equiv.refl (Fin (k + 1)))
  let A' := A.map eWord.symm.toEmbedding
  have hA' : (A'.dens : ℝ) = (A.dens : ℝ) := by
    simp only [A', Finset.dens_map_equiv]
  have havg :
      (A.dens : ℝ) ≤ Finset.expect Finset.univ (fun y : Fin (n - m) → Fin (k + 1) ↦
        ((fiber A' y).dens : ℝ)) := by
    rw [average_density_fiber, hA']
  obtain ⟨y, _, hy⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty havg
  refine ⟨y, ?_⟩
  have hword (x : Fin m → Fin (k + 1)) :
      eWord (Sum.elim y x) = prefixCoordinateWord hmn x y := by
    funext i
    cases h : (prefixCoordinateEquiv hmn).symm i <;>
      simp [eWord, eCoord, prefixCoordinateWord, Equiv.arrowCongr, Sum.elim, h,
        Function.comp_apply]
  have hfiber : fiber A' y = Finset.univ.filter fun x : Fin m → Fin (k + 1) ↦
      prefixCoordinateWord hmn x y ∈ A := by
    ext x
    simp only [mem_fiber, Finset.mem_filter, Finset.mem_univ, true_and, A',
      Finset.mem_map_equiv, Equiv.symm_symm]
    rw [hword]
  rwa [← hfiber]
end DensityHalesJewett
