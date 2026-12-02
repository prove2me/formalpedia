-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frameOp_sub_zero_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:15.37151+00:00
-- url     : https://prove2.me/submissions/aa493174-b9d9-4d1d-8fea-a56481b3929a

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Theorems.hex_9e.hex_3d.Thm_UnitaryProducts_PaperProof_summable_frameOp_positive
public import Theorems.hex_e7.hex_90.Thm_UnitaryProducts_PaperProof_commutatorSeries_eq_tsum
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
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (Ω D : 𝕄)
    (ha : ‖I • adL Ω‖ < 2 * π) :
    frameOp Ω D - (frameBound 0 : ℂ) • D = ∑' n : ℕ,
      ((frameCoeff (n + 1) : ℝ) : ℂ) • (adL Ω ^ (n + 1)) D := by
  have ha' : ‖adL Ω‖ < 2 * π := by simpa only [norm_smul, Complex.norm_I, one_mul] using ha
  change commutatorSeries frameCoeff Ω D - (frameBound 0 : ℂ) • D = _
  rw [commutatorSeries_eq_tsum frame_nonnegativeSeries Ω D ha',
    (summable_frameOp_positive Ω D ha).tsum_eq_zero_add]
  have hzero : frameBound 0 = frameCoeff 0 := by
    unfold frameBound
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]
    simp
  simp only [hzero, pow_zero, ContinuousLinearMap.one_apply, add_sub_cancel_left]
end UnitaryProducts.PaperProof
