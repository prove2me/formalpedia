-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.odd_resonance_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:31:48.501589+00:00
-- url     : https://prove2.me/submissions/979d6ed9-dac2-467d-99ce-9b5a76f76f9b

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_85.hex_bd.Thm_UnitaryProducts_PaperProof_Spin_step_power_uniform
public import Theorems.hex_83.hex_27.Thm_UnitaryProducts_PaperProof_Spin_frozen_phase_uniform
public import Theorems.hex_3d.hex_34.Thm_UnitaryProducts_PaperProof_Spin_resonant_axis_distance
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
theorem _root_.solution {ω : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π) :
    ∃ C > 0, ∃ δ > 0, ∀ θ : ℝ, |θ| < δ → ∀ T m : ℕ, 0 < T →
      (T : ℝ) * ω = (2 * m + 1) * π →
      |(T : ℝ) * ‖frameError ω θ T‖ - (T : ℝ) *
        ‖angleAxis (stepAngle ω (θ / (2 * T))) -
          angleAxis (Real.arctan (θ / (ω * T)))‖| ≤ C * θ ^ 2 := by
  obtain ⟨C, hC, δ, hδ, hstep⟩ := step_power_uniform hω hω2
  refine ⟨C + 1 / ω, by positivity, δ, hδ, ?_⟩
  intro θ hθ T m hT hodd
  let N := angleAxis (stepAngle ω (θ / (2 * T)))
  let M := angleAxis (Real.arctan (θ / (ω * T)))
  let P := step ω (θ / (2 * T)) ^ T
  let U := evol ((ω * T) • X - θ • Z) (1 / 2)
  let R := evol N ((T : ℝ) * (ω / 2))
  let Q := evol M ((T : ℝ) * (ω / 2))
  have haxis : ‖R - Q‖ = ‖N - M‖ := resonant_axis_distance _ _ ω m hodd
  have he : frameError ω θ T = P - U := rfl
  have hnorm := abs_norm_sub_norm_le (P - U) (R - Q)
  have hrearrange : P - U - (R - Q) = (P - R) - (U - Q) := by abel
  rw [hrearrange, haxis] at hnorm
  have ht : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  have hscaled := mul_le_mul_of_nonneg_left
    (hnorm.trans (norm_sub_le (P - R) (U - Q))) ht
  have hpow : (T : ℝ) * ‖P - R‖ ≤ C * θ ^ 2 := hstep θ hθ T hT
  have hfrozen : (T : ℝ) * ‖U - Q‖ ≤ θ ^ 2 / ω := by
    convert frozen_phase_uniform hω θ hT using 1
    dsimp [U, Q, M]
    congr 3
    ring
  rw [he, ← mul_sub, abs_mul, abs_of_nonneg ht]
  calc
    _ ≤ (T : ℝ) * (‖P - R‖ + ‖U - Q‖) := hscaled
    _ = (T : ℝ) * ‖P - R‖ + (T : ℝ) * ‖U - Q‖ := mul_add _ _ _
    _ ≤ C * θ ^ 2 + θ ^ 2 / ω := add_le_add hpow hfrozen
    _ = (C + 1 / ω) * θ ^ 2 := by ring
end UnitaryProducts.PaperProof.Spin
