-- Prove2me | solution 1 for GlobalTheory.VertChart.e_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:02:03.905934+00:00
-- url     : https://prove2.me/submissions/aec5eef2-3671-43f7-9ed8-d212c25b62b1

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvature
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram Filter Topology
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.VertChart
variable {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι]
variable {n : ℕ} {U : Set (ι → ℂ)} {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E}
  {π : E → ι → ℂ} {A e : E → Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.VertChart
theorem _root_.solution (hE : IsUnitaryFlagFrame Y H π A e) {x : E} (hx : x ∈ Y) :
    IsUnit (e x).det := by
  have h1 : (e x)ᵀ * (H (π x) * (e x)ᴴᵀ) = 1 := by
    ext k l
    have := hE.unitary x hx k l
    rw [form_eq_sum] at this
    rw [one_apply, ← this]
    simp only [mul_apply, transpose_apply, conjTranspose_apply, star_def, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
  have h2 := congrArg det h1
  rw [det_mul, det_one, det_transpose] at h2
  exact isUnit_iff_exists_inv.2 ⟨_, h2⟩
end GlobalTheory.VertChart
