-- Prove2me | solution 1 for UnitaryProducts.PaperProof.norm_cubicPowDerivative_ad_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:57:27.089044+00:00
-- url     : https://prove2.me/submissions/08a56f2b-8af8-478a-b8c1-4e4c851e5300

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_dc.hex_60.Thm_UnitaryProducts_PaperProof_cubicPowDerivative_outer_sum
public import Theorems.hex_72.hex_db.Thm_UnitaryProducts_PaperProof_norm_ad_insertion_le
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
theorem _root_.solution [NeZero d] {Ω : 𝕄}
    (hΩ : Ω.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w)
    (A D : 𝕄) (n : ℕ) :
    ‖cubicPowDerivative (adL Ω) (adL A) n D‖ ≤
      2 * n * w ^ (n - 1) * ‖A‖ * ‖D‖ := by
  rw [cubicPowDerivative_outer_sum]
  calc
    _ ≤ ∑ k ∈ Finset.range n,
        ‖(adL Ω ^ k) (adL A ((adL Ω ^ (n - 1 - k)) D))‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, 2 * w ^ (n - 1) * ‖A‖ * ‖D‖ := by
      apply Finset.sum_le_sum
      intro k hk
      simpa only [Complex.ofReal_one, one_smul, mul_one] using
        norm_ad_insertion_le hΩ hw0 hwidth A D (Finset.mem_range.mp hk) zero_le_one
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
end UnitaryProducts.PaperProof
