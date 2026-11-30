-- Prove2me | solution 1 for dirichletEigenvalue_iUnion_directed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:10.516731+00:00
-- url     : https://prove2.me/submissions/cdcf1af6-1b57-493e-853d-d7ee5e07ecc2

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_2c.hex_90.Thm_dirichletEigenvalue_anti
public import Theorems.hex_8e.hex_94.Thm_exists_testFunctions_of_directed

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory
theorem _root_.solution {ι : Type*} [Nonempty ι]
    (Ωs : ι → Set ℂ) (hopen : ∀ i, IsOpen (Ωs i)) (hdir : Directed (· ⊆ ·) Ωs) (j : ℕ) :
    dirichletEigenvalue (⋃ i, Ωs i) j = ⨅ i, dirichletEigenvalue (Ωs i) j := by
  apply le_antisymm
  · exact le_iInf fun i => dirichletEigenvalue_anti (Set.subset_iUnion Ωs i) j
  · conv_rhs => unfold dirichletEigenvalue
    refine le_iInf fun V => le_iInf fun hV => le_iInf fun hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [dirichletEigenvalue_zero]
    · have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (hj ▸ hjpos)
      obtain ⟨i, hi⟩ := exists_testFunctions_of_directed Ωs hopen hdir le_rfl V hV
      refine iInf_le_of_le i ?_
      unfold dirichletEigenvalue
      exact iInf_le_of_le V (iInf_le_of_le hi (iInf_le_of_le hj le_rfl))
