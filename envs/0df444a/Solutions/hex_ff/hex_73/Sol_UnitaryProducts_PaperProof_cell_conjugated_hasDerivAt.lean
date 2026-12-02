-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_conjugated_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:58:43.482296+00:00
-- url     : https://prove2.me/submissions/02933431-bf0f-4f75-a784-b414f0a01726

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_99.hex_a6.Thm_UnitaryProducts_commute_evol
public import Theorems.hex_5f.hex_d2.Thm_UnitaryProducts_hasDerivAt_evol
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (Ω D : 𝕄) {Y : ℝ → 𝕄} {τ : ℝ}
    (hY : HasDerivAt Y (τ • D - I • (Ω * Y τ - Y τ * Ω)) τ) :
    HasDerivAt (fun t ↦ evol Ω (-t) * Y t * evol Ω t)
      (τ • (evol Ω (-τ) * D * evol Ω τ)) τ := by
  have hcomm (t : ℝ) : Ω * evol Ω t = evol Ω t * Ω := by
    have hh := (commute_evol Ω t).eq
    simp only [smul_mul_assoc, mul_smul_comm] at hh
    exact (smul_right_injective 𝕄 (neg_ne_zero.mpr I_ne_zero)) hh
  have hn : HasDerivAt (fun t : ℝ ↦ evol Ω (-t))
      (I • (Ω * evol Ω (-τ))) τ := by
    refine (((hasDerivAt_evol Ω (-τ)).scomp τ (hasDerivAt_neg τ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [smul_mul_assoc, neg_smul, neg_neg, one_smul, neg_mul]
  refine (((hn.mul hY).mul (hasDerivAt_evol Ω τ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [Pi.mul_apply, smul_mul_assoc, mul_smul_comm, smul_sub, neg_smul,
    neg_mul, mul_neg, add_mul, mul_sub, sub_mul, mul_assoc]
  rw [← mul_assoc Ω (evol Ω (-τ)), hcomm (-τ)]
  simp only [mul_assoc]
  module
end UnitaryProducts.PaperProof
