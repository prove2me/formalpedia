-- Prove2me | solution 1 for UnitaryProducts.PaperProof.general_series_eigenbasis_entry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:57:31.996532+00:00
-- url     : https://prove2.me/submissions/7c8abf4e-b598-4d64-8c8d-22c5a2c072b5

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_c3.hex_ff.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_summable_norm
public import Theorems.hex_e7.hex_90.Thm_UnitaryProducts_PaperProof_commutatorSeries_eq_tsum
public import Theorems.hex_70.hex_5a.Thm_UnitaryProducts_PaperProof_ad_power_arbitrary_eigenbasis_entry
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
theorem _root_.solution [NeZero d] {c : ℕ → ℝ}
    (hc : NonnegativeSeries c) (Ω D : 𝕄) (ha : ‖adL Ω‖ < 2 * π)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (ev : Fin d → ℝ)
    (hdiag : star (U : 𝕄) * Ω * (U : 𝕄) = Matrix.diagonal (fun p ↦ (ev p : ℂ)))
    (p q : Fin d) :
    (star (U : 𝕄) * commutatorSeries c Ω D * (U : 𝕄)) p q =
      (scalarSeries c (ev p - ev q) : ℂ) * (star (U : 𝕄) * D * (U : 𝕄)) p q := by
  have hs : Summable (fun n : ℕ ↦ (c n : ℂ) • adL Ω ^ n) :=
    (hc.summable_norm (A := 𝕄 →L[ℂ] 𝕄) (a := adL Ω) le_rfl ha).of_norm
  have hsD := (ContinuousLinearMap.apply ℂ 𝕄 D).summable hs
  have he := ((entryCLM p q).comp
    (ContinuousLinearMap.mulLeftRight ℂ 𝕄 (star (U : 𝕄)) (U : 𝕄))).map_tsum hsD
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
    ContinuousLinearMap.apply_apply,
    show ∀ X : 𝕄, entryCLM p q X = X p q from fun _ ↦ rfl] at he
  rw [commutatorSeries_eq_tsum hc Ω D ha, scalarSeries,
    Complex.ofReal_tsum, ← tsum_mul_right]
  erw [he]
  apply tsum_congr
  intro n
  simp only [ContinuousLinearMap.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [ad_power_arbitrary_eigenbasis_entry Ω D U ev hdiag]
  ring
end UnitaryProducts.PaperProof
