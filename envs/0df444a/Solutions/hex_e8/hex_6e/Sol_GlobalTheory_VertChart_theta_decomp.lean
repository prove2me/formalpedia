-- Prove2me | solution 1 for GlobalTheory.VertChart.theta_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:33:03.948689+00:00
-- url     : https://prove2.me/submissions/9b916491-c7cf-495c-a0f4-1b8bca641dd3

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvature
import Theorems.hex_32.hex_d3.Thm_GlobalTheory_VertChart_theta_vert
import Theorems.hex_1d.hex_3f.Thm_GlobalTheory_VertChart_smooth_at
import Theorems.hex_5a.hex_f7.Thm_GlobalTheory_HermFrame_mdel_mul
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
theorem _root_.solution (hF : IsFlagFamily Y U π A) (hE : IsUnitaryFlagFrame Y H π A e) {y ξ : E}
    (hy : y ∈ Y) (hv : fderiv ℂ π y ξ = 0) :
    thetaOneZero H π e y ξ = ((A y)⁻¹ * e y)⁻¹ * mdel (fun x => (A x)⁻¹ * e x) y ξ +
      ((A y)⁻¹ * e y)⁻¹ * flagDeriv A y ξ * ((A y)⁻¹ * e y) := by
  obtain ⟨hA, he⟩ := smooth_at hF hE hy
  have hAu := hF.isUnit y hy
  have hT : MContDiffAt 1 (fun x => (A x)⁻¹ * e x) y := (hA.inv hAu).mul he
  have heq : e =ᶠ[𝓝 y] fun x => A x * ((A x)⁻¹ * e x) :=
    Filter.mem_of_superset (hF.isOpen.mem_nhds hy) fun x hx =>
      (mul_nonsing_inv_cancel_left _ _ (hF.isUnit x hx)).symm
  have hm : mdel e y ξ = A y * mdel (fun x => (A x)⁻¹ * e x) y ξ +
      mdel A y ξ * ((A y)⁻¹ * e y) := by
    rw [mdel_congr heq, mdel_mul hA hT]
  have hey : e y = A y * ((A y)⁻¹ * e y) := (mul_nonsing_inv_cancel_left _ _ hAu).symm
  rw [theta_vert H π e y ξ hv, hm]
  conv_lhs => rw [hey]
  rw [Matrix.mul_inv_rev, Matrix.mul_add, flagDeriv]
  congr 1
  · rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hAu]
  · simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hAu]
end GlobalTheory.VertChart
