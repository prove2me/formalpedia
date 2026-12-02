-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cubicPowDerivative_outer_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:20:02.498982+00:00
-- url     : https://prove2.me/submissions/9621a591-c761-45e4-b361-cb03a72e07b3

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (Ω A D : 𝕄) (n : ℕ) :
    cubicPowDerivative (adL Ω) (adL A) n D =
      ∑ k ∈ Finset.range n, (adL Ω ^ k) (adL A ((adL Ω ^ (n - 1 - k)) D)) := by
  simp only [cubicPowDerivative, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.mul_apply]
  rw [← Finset.sum_range_reflect
    (fun k ↦ (adL Ω ^ k) (adL A ((adL Ω ^ (n - 1 - k)) D))) n]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
  simp only [Nat.sub_sub_self hk']
end UnitaryProducts.PaperProof
