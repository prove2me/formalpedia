-- Prove2me | solution 1 for UnitaryProducts.PaperProof.sharp_example_computation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:20:45.894189+00:00
-- url     : https://prove2.me/submissions/fed079a4-57b8-4d63-967a-f85b80b40f05

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Theorems.hex_f9.hex_e7.Thm_UnitaryProducts_PaperProof_sharp_phase_error
public import Theorems.hex_c2.hex_ba.Thm_UnitaryProducts_Paper_sharpFamily_derivative_supNorm
public import Theorems.hex_97.hex_03.Thm_UnitaryProducts_Paper_sharpFamily_hypotheses
public import Theorems.hex_2c.hex_a5.Thm_UnitaryProducts_Prose_quadratic_endpoints
public import Theorems.hex_ba.hex_0b.Thm_UnitaryProducts_Prose_sharp_evolution_endpoint_via_integral
public import Theorems.hex_e8.hex_95.Thm_UnitaryProducts_Prose_sharp_unit_step_expanded
public import Theorems.hex_91.hex_4a.Thm_UnitaryProducts_Prose_sharp_unit_step_exponentials
public import Theorems.hex_c7.hex_41.Thm_UnitaryProducts_Prose_sum_sample_squares
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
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
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution (T : ℕ) (hT : 1 ≤ T) :
    let H := sharpFamily
    let Z := Matrix.diagonal ![(1 : ℂ), -1]
    (IsTimeDepHamiltonian H) ∧
    ContDiffOn ℝ 1 H (Icc (0 : ℝ) 1) ∧
    unitSupNorm (derivWithin H (Icc (0 : ℝ) 1)) = 2 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤
        2 * |t - s|) ∧
    (∀ j : ℕ, j ≤ T → ∀ hj : (H (j / T)).IsHermitian, ∀ p q,
      |hj.eigenvalues p - hj.eigenvalues q| ≤ 2) ∧
    (∃ U : ℝ → Matrix (Fin 2) (Fin 2) ℂ, IsEvolution (fun t ↦ H (t / T)) U 0 T) ∧
    (∀ U : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      IsEvolution (fun t ↦ H (t / T)) U 0 T →
      U T = evol Z ((T : ℝ) / 3) ∧
      (unitProduct H T).1 = evol Z (∑ j ∈ Finset.range T, ((j : ℝ) / T) ^ 2) ∧
      (unitProduct H T).1 = evol Z (((T : ℝ) - 1) * (2 * T - 1) / (6 * T)) ∧
      evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) =
        evol Z ((T : ℝ) / 3 + 1 / (6 * T)) ∧
      ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - U T‖ =
        2 * Real.sin (1 / (12 * T)) ∧
      ‖(unitProduct H T).1 - U T‖ = 2 * Real.sin (1 / 4 - 1 / (12 * T))) := by
  intro H Z
  have ht : 0 < T := by omega
  have htr : 0 < (T : ℝ) := Nat.cast_pos.mpr ht
  obtain ⟨hh, hc, hl, _hb, hw, hu⟩ := sharpFamily_hypotheses (N := T) htr
  refine ⟨hh, hc, sharpFamily_derivative_supNorm, hl, ?_, hu, ?_⟩
  · simpa only [div_self htr.ne', one_mul, mul_div_cancel_right₀ _ htr.ne'] using hw
  · intro U hU
    obtain ⟨hs, _, _⟩ := Prose.sharp_unit_step_exponentials ht hU
    have hUend := Prose.sharp_evolution_endpoint_via_integral htr hU
    have hp : (unitProduct H T).1 =
        evol Z (((T : ℝ) - 1) * (2 * T - 1) / (6 * T)) := by
      rw [hs]
      congr 1
      simp_rw [div_pow]
      rw [← Finset.sum_div, Prose.sum_sample_squares]
      field_simp [htr.ne']
    have he : evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) =
        evol Z ((T : ℝ) / 3 + 1 / (6 * T)) := by
      change evol (sharpFamily 1) (1 / 2) * (unitProduct sharpFamily T).1 *
        evol (sharpFamily 0) (-(1 / 2)) = _
      rw [Prose.quadratic_endpoints.1, Prose.quadratic_endpoints.2,
        Prose.sharp_unit_step_expanded ht hU]
      have hzero : evol (0 : Matrix (Fin 2) (Fin 2) ℂ) (-(1 / 2)) = 1 := by simp [evol]
      rw [hzero, mul_one, ← evol_add]
      congr 1
      ring
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast ht
    have hx0 : 0 < 1 / (12 * (T : ℝ)) := by positivity
    have hx1 : 1 / (12 * (T : ℝ)) ≤ 1 / 12 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    -- The paper's one computation specializes to the two endpoint phases.
    have hf : ‖evol (H 1) (1 / 2) * (unitProduct H T).1 *
        evol (H 0) (-(1 / 2)) - U T‖ = 2 * Real.sin (1 / (12 * T)) := by
      dsimp only [H]
      rw [Prose.quadratic_endpoints.1, Prose.quadratic_endpoints.2]
      have hz : evol (0 : Matrix (Fin 2) (Fin 2) ℂ) (-(1 / 2)) = 1 := by simp [evol]
      rw [hz, mul_one]
      rw [(sharp_phase_error ht hU (1 / 2)).1, (sharp_phase_error ht hU (1 / 2)).2]
      rw [show ((1 / 2 : ℝ) - 1 / 2 + 1 / (6 * T)) / 2 =
          1 / (12 * T) by ring]
      rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hx0
        (by linarith [Real.pi_gt_three]))]
    have hn : ‖(unitProduct H T).1 - U T‖ =
        2 * Real.sin (1 / 4 - 1 / (12 * T)) := by
      have h := (sharp_phase_error ht hU 0).1.trans (sharp_phase_error ht hU 0).2
      simp only [evol_zero, one_mul] at h
      rw [h]
      rw [show ((0 : ℝ) - 1 / 2 + 1 / (6 * T)) / 2 =
          -(1 / 4 - 1 / (12 * T)) by ring, Real.sin_neg, abs_neg]
      rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi
        (by linarith : 0 < 1 / 4 - 1 / (12 * (T : ℝ)))
        (by linarith [Real.pi_gt_three]))]
    exact ⟨hUend, hs, hp, he, hf, hn⟩
end UnitaryProducts.PaperProof
