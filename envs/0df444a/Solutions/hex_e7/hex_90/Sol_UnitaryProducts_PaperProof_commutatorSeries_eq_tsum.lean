-- Prove2me | solution 1 for UnitaryProducts.PaperProof.commutatorSeries_eq_tsum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:20:42.517152+00:00
-- url     : https://prove2.me/submissions/42a85a01-de0a-4dc7-8fa8-7ff2163a9663

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_c3.hex_ff.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_summable_norm
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_bc.hex_06.Thm_UnitaryProducts_tsum_apply_of_summable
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
theorem _root_.solution [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    (Ω D : 𝕄) (ha : ‖adL Ω‖ < 2 * π) :
    commutatorSeries c Ω D = ∑' n, (c n : ℂ) • (adL Ω ^ n) D := by
  have hs : Summable (fun n : ℕ ↦ (c n : ℂ) • adL Ω ^ n) :=
    (hc.summable_norm (A := 𝕄 →L[ℂ] 𝕄) (a := adL Ω) le_rfl ha).of_norm
  rw [commutatorSeries, algebraSeries, tsum_apply_of_summable hs]
  simp only [ContinuousLinearMap.smul_apply]
end UnitaryProducts.PaperProof
