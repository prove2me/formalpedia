-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.evolution_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:23:28.544979+00:00
-- url     : https://prove2.me/submissions/7e740adc-26a0-4095-b5c8-b7ff012be6a3

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_6a.hex_9e.Thm_UnitaryProducts_PaperProof_Spin_solution_derivative
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
public import Theorems.hex_ea.hex_3d.Thm_UnitaryProducts_evolution_eq_of_solves_off_countable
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
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (ω θ : ℝ) {T : ℕ} (hT : 0 < T)
    {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsEvolution (fun t ↦ family ω θ (t / T)) U 0 T) :
    U T = evol Z (θ / 2) * evol (((ω * T : ℝ) • X) - θ • Z) (1 / 2) := by
  obtain ⟨hUc, hU0, _, S, hS, hUd⟩ := hU
  have hsolc : Continuous (Spin.solution ω θ T) :=
    continuous_iff_continuousAt.mpr fun t ↦ (solution_derivative ω θ T t).continuousAt
  have hsol0 : Spin.solution ω θ T 0 = 1 := by simp [Spin.solution, evol_zero]
  have heq := evolution_eq_of_solves_off_countable S ∅ hS Set.countable_empty
    (fun t _ ↦ family_hermitian ω θ (t / T)) hUc hsolc.continuousOn hU0 hsol0
    (fun t ht hn ↦ hUd t ⟨ht.1.le, ht.2.le⟩ hn)
    (fun t _ _ ↦ (solution_derivative ω θ T t).hasDerivWithinAt)
  rw [heq (by exact ⟨Nat.cast_nonneg T, le_rfl⟩)]
  unfold Spin.solution
  have htr : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hang : θ / (2 * T) * T = θ / 2 := by field_simp
  rw [hang]
  congr 1
  have hgen : (T : ℝ) • ((ω / 2) • X - (θ / (2 * T)) • Z) =
      (1 / 2 : ℝ) • ((ω * T) • X - θ • Z) := by
    simp only [smul_sub, smul_smul]
    rw [show (T : ℝ) * (ω / 2) = 1 / 2 * (ω * T) by ring,
      show (T : ℝ) * (θ / (2 * T)) = 1 / 2 * θ by field_simp]
  unfold evol
  rw [smul_comm (T : ℝ) (-I), smul_comm (1 / 2 : ℝ) (-I), hgen]
end UnitaryProducts.PaperProof.Spin
