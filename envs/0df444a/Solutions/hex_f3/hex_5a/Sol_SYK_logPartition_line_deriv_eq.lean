-- Prove2me | solution 1 for SYK.logPartition_line_deriv_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:07:53.584164+00:00
-- url     : https://prove2.me/submissions/3b7ecbbb-7261-4245-8d54-f752ac33b074

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
public import Definitions.hex_d5.hex_5d.Def_SYK_SuperConcentration_MajoranaBound
public import Definitions.hex_76.hex_ec.Def_SYK_SuperConcentration_Main
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_b9.hex_94.Thm_SYK_hasDerivAt_trace_exp_affine
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_ee.hex_41.Thm_SYK_normalizedHamiltonian_affine
public import Theorems.hex_9d.hex_73.Thm_SYK_normalizedHamiltonian_self_adjoint
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_ed.hex_25.Thm_SYK_partitionFunction_pos
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean


section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open MeasureTheory
open ProbabilityTheory
namespace SYK
open GaussianConcentration
private theorem hasDerivAt_logPartition_line
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (J V : CouplingSpace P.N P.q) (s : ℝ) :
    let Hs := normalizedHamiltonian P M (J + s • V)
    let Bs := -(β : ℂ) • normalizedHamiltonian P M V
    HasDerivAt (fun r : ℝ ↦ logPartition P β M (J + r • V))
      ((Matrix.trace (Bs * gibbsOperator (β : ℂ) Hs)).re /
        (partitionFunction (β : ℂ) Hs).re) s := by
  dsimp only
  let A : Matrix d d ℂ :=
    -(β : ℂ) • normalizedHamiltonian P M J
  let B : Matrix d d ℂ :=
    -(β : ℂ) • normalizedHamiltonian P M V
  have hexp (r : ℝ) :
      -(β : ℂ) •
          normalizedHamiltonian P M (J + r • V) =
        A + r • B := by
    rw [normalizedHamiltonian_affine]
    dsimp [A, B]
    module
  have hexp' (r : ℝ) :
      -((β : ℂ) •
          normalizedHamiltonian P M (J + r • V)) =
        A + r • B := by
    rw [← neg_smul]
    exact hexp r
  have htrace := hasDerivAt_trace_exp_affine A B s
  have hre := (hasDerivAt_const s Complex.reCLM).clm_apply htrace
  have hpos : 0 < (partitionFunction (β : ℂ)
      (normalizedHamiltonian P M (J + s • V))).re :=
    partitionFunction_pos β (normalizedHamiltonian_self_adjoint P M _)
  have hpos' : 0 < Complex.reCLM
      (Matrix.trace (NormedSpace.exp (A + s • B))) := by
    have h := hpos
    rw [partitionFunction, gibbsOperator, hexp s] at h
    simpa using h
  have hlog := hre.log (ne_of_gt hpos')
  convert hlog using 1
  · funext r
    simp only [logPartition, partitionFunction, gibbsOperator,
      Complex.reCLM_apply]
    rw [hexp r]
  · simp only [B, partitionFunction, gibbsOperator, Complex.reCLM_apply]
    rw [hexp s]
    simp [B, smul_smul, smul_neg]
end SYK
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open MeasureTheory
open ProbabilityTheory
open SYK
open GaussianConcentration
namespace SYK
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (J V : CouplingSpace P.N P.q) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ logPartition P β M (J + r • V))
      (-(β : ℝ) * (expectation
        (thermalDensity β
          (normalizedHamiltonian P M (J + s • V)))
        (normalizedHamiltonian P M V)).re) s := by
  convert hasDerivAt_logPartition_line P β M J V s using 1
  unfold expectation thermalDensity
  simp [Matrix.trace_smul]
  ring_nf
  rw [Matrix.trace_mul_comm]
end SYK
