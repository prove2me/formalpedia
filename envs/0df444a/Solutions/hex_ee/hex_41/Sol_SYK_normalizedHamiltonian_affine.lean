-- Prove2me | solution 1 for SYK.normalizedHamiltonian_affine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:58:42.543881+00:00
-- url     : https://prove2.me/submissions/2bcea052-d545-4557-9273-14a336e13360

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
    (P : Params) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (J V : CouplingSpace P.N P.q) (s : ℝ) :
    normalizedHamiltonian P M (J + s • V) =
      normalizedHamiltonian P M J +
        s • normalizedHamiltonian P M V := by
  classical
  simp only [normalizedHamiltonian, hamiltonian]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro I _hI
  change ((couplingScale P * (J I + s * V I) : ℝ) : ℂ) •
      M.interactionOperator I =
    ((couplingScale P * J I : ℝ) : ℂ) • M.interactionOperator I +
      s • (((couplingScale P * V I : ℝ) : ℂ) • M.interactionOperator I)
  rw [← smul_assoc, ← add_smul]
  congr 1
  rw [Complex.real_smul]
  push_cast
  ring
end SYK
