-- Prove2me | solution 1 for HansonWright.card_powerset_filter_mem_notMem_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:58:34.813774+00:00
-- url     : https://prove2.me/submissions/a6c975e1-7a4c-4ac0-be36-1844ba6751de

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm

attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (((Finset.univ : Finset (Fin n)).powerset.filter
      (fun s => i ∈ s ∧ j ∉ s)).card) =
      (((((Finset.univ : Finset (Fin n)).erase i).erase j).powerset).card) := by
  classical
  let S : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powerset.filter (fun s => i ∈ s ∧ j ∉ s)
  let T : Finset (Finset (Fin n)) :=
    (((Finset.univ : Finset (Fin n)).erase i).erase j).powerset
  change S.card = T.card
  refine Finset.card_nbij' (fun u => u.erase i) (fun u => insert i u) ?_ ?_ ?_ ?_
  · intro u hu
    have hu' :
        u ∈ (Finset.univ : Finset (Fin n)).powerset.filter
          (fun s => i ∈ s ∧ j ∉ s) := by
      simpa [S] using hu
    dsimp [T]
    change u.erase i ∈ ((((Finset.univ : Finset (Fin n)).erase i).erase j).powerset)
    rw [Finset.mem_filter, Finset.mem_powerset] at hu'
    rw [Finset.mem_powerset]
    intro k hk
    rw [Finset.mem_erase] at hk ⊢
    refine ⟨?_, ?_⟩
    · intro hkj
      exact hu'.2.2 (by simpa [hkj] using hk.2)
    · rw [Finset.mem_erase]
      exact ⟨hk.1, Finset.mem_univ k⟩
  · intro u hu
    have hu_set : (u : Set (Fin n)) ⊆ (Set.univ \ {i}) \ {j} := by
      simpa [T, Finset.mem_powerset] using hu
    have hu_sub : u ⊆ (((Finset.univ : Finset (Fin n)).erase i).erase j) := by
      intro k hk
      have hkset := hu_set hk
      rw [Finset.mem_erase, Finset.mem_erase]
      simp at hkset
      exact ⟨hkset.2, hkset.1, Finset.mem_univ k⟩
    dsimp [S]
    change insert i u ∈
      ((Finset.univ : Finset (Fin n)).powerset.filter (fun s => i ∈ s ∧ j ∉ s))
    rw [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro k hk
      exact Finset.mem_univ k
    · constructor
      · exact Finset.mem_insert_self i u
      · intro hju
        rw [Finset.mem_insert] at hju
        rcases hju with hji | hju
        · exact hij hji.symm
        · have hj_erase := hu_sub hju
          exact (Finset.mem_erase.mp hj_erase).1 rfl
  · intro u hu
    have hu' :
        u ∈ (Finset.univ : Finset (Fin n)).powerset.filter
          (fun s => i ∈ s ∧ j ∉ s) := by
      simpa [S] using hu
    rw [Finset.mem_filter] at hu'
    exact Finset.insert_erase hu'.2.1
  · intro u hu
    dsimp [T] at hu
    have hi_not : i ∉ u := by
      intro hiu
      have hi_erase := (Finset.mem_powerset.mp hu) hiu
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hi_erase).2).1 rfl
    exact Finset.erase_insert hi_not
end HansonWright
