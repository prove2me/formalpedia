-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.precessing_spin_optimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:07.155773+00:00
-- url     : https://prove2.me/submissions/ea9ae283-1bc0-400b-b105-652258532c06

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_5c.hex_a0.Thm_UnitaryProducts_PaperProof_Spin_general_axis_norm_limit
public import Theorems.hex_e5.hex_fc.Thm_UnitaryProducts_PaperProof_Spin_odd_resonance_uniform
public import Theorems.hex_76.hex_ac.Thm_UnitaryProducts_PaperProof_Spin_familySlope_norm
public import Theorems.hex_a4.hex_27.Thm_UnitaryProducts_PaperProof_Spin_familySlope_supNorm
public import Theorems.hex_52.hex_50.Thm_UnitaryProducts_PaperProof_endpoint_coefficient_optimal_time_first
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
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {w c A B : ℝ} (hw : 0 < w) (hw2 : w < 2 * π)
    (hcomparison : ∀ (ω : ℝ) (T : ℕ), 0 < ω → ω < w → 0 < T → ∀ θ : ℝ,
      (T : ℝ) * ‖frameError ω θ T‖ ≤
        c * (‖familySlope ω θ 0‖ + ‖familySlope ω θ 1‖) +
        A * (ω * θ ^ 2 / 2) + B * unitSupNorm (familySlope ω θ) ^ 2) :
    1 / (2 * w * Real.sin (w / 2)) - 1 / w ^ 2 ≤ c := by
  apply endpoint_coefficient_optimal_time_first
    (E := fun ω T θ ↦ (T : ℝ) * ‖frameError ω θ T‖)
    (A := fun ω T θ ↦ (T : ℝ) * ‖angleAxis (stepAngle ω (θ / (2 * T))) -
      angleAxis (Real.arctan (θ / (ω * T)))‖) hw hw2
  · intro ω hω hωw θ
    exact general_axis_norm_limit hω (hωw.trans hw2) θ
  · intro ω hω hωw
    obtain ⟨C, _, δ, hδ, hbound⟩ := odd_resonance_uniform hω (hωw.trans hw2)
    refine ⟨C, ?_⟩
    have hsmall : ∀ᶠ θ : ℝ in 𝓝[≠] 0, |θ| < δ :=
      (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy ↦ by
        simpa only [Real.dist_eq, sub_zero] using hy⟩).filter_mono nhdsWithin_le_nhds
    filter_upwards [hsmall] with θ hθ
    exact hbound θ hθ
  · intro ω hω hωw
    refine ⟨A * ω / 2 + B * ω ^ 2 / 4, Eventually.of_forall (fun θ T _ hT _ ↦ ?_)⟩
    have hh := hcomparison ω T hω hωw hT θ
    rw [familySlope_norm hω.le, familySlope_norm hω.le, familySlope_supNorm hω.le] at hh
    convert hh using 1
    simp only [div_pow, mul_pow, sq_abs]
    ring
end UnitaryProducts.PaperProof.Spin
