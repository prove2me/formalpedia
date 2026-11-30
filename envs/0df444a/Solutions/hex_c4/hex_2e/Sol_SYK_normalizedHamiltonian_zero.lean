-- Prove2me | solution 1 for SYK.normalizedHamiltonian_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:57:46.251173+00:00
-- url     : https://prove2.me/submissions/87c5c7a4-59de-4e66-b2cc-78af98bb4b0f

module
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
attribute [local simp] SYK.length_orderedIndices


attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean

set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal
open MeasureTheory
open ProbabilityTheory
open SYK
namespace SYK
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (M : MajoranaSystem P.N (Matrix d d ℂ)) :
    normalizedHamiltonian P M 0 = 0 := by
  simp [normalizedHamiltonian, hamiltonian]
end SYK
