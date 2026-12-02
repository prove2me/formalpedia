-- Prove2me | solution 1 for UnitaryProducts.PaperProof.sharp_phase_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:19:46.580659+00:00
-- url     : https://prove2.me/submissions/7348afd0-1238-4f7d-b5bc-3ef185bcf401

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
public import Theorems.hex_6f.hex_24.Thm_UnitaryProducts_Paper_entry_rounding_obstruction
public import Theorems.hex_a2.hex_9f.Thm_UnitaryProducts_Prose_localSteps_evol_smul_sharp
public import Theorems.hex_ba.hex_0b.Thm_UnitaryProducts_Prose_sharp_evolution_endpoint_via_integral
public import Theorems.hex_e8.hex_95.Thm_UnitaryProducts_Prose_sharp_unit_step_expanded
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
theorem _root_.solution {T : ℕ} (hT : 0 < T)
    {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsEvolution (fun t ↦ sharpFamily (t / T)) U 0 T) (b : ℝ) :
    let Z := Matrix.diagonal ![(1 : ℂ), -1]
    ‖evol Z b * (unitProduct sharpFamily T).1 - U T‖ =
      ‖evol Z (b - 1 / 2 + 1 / (6 * T)) - 1‖ ∧
    ‖evol Z (b - 1 / 2 + 1 / (6 * T)) - 1‖ =
      2 * |Real.sin ((b - 1 / 2 + 1 / (6 * T)) / 2)| := by
  intro Z
  have hscale (x : ℝ) : x • Z = Matrix.diagonal ![(x : ℂ), -(x : ℂ)] := by
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    fin_cases i <;> simp [Complex.real_smul]
  have hdiag (x : ℝ) : evol Z x =
      evol (Matrix.diagonal ![(x : ℂ), -(x : ℂ)]) 1 := by
    rw [← hscale x, Prose.localSteps_evol_smul_sharp, one_mul]
  have hdist (x y : ℝ) : ‖evol Z x - evol Z y‖ =
      2 * |Real.sin ((x - y) / 2)| := by
    rw [hdiag x, hdiag y, entry_rounding_obstruction, one_mul]
  have heval : ‖evol Z (b - 1 / 2 + 1 / (6 * T)) - 1‖ =
      2 * |Real.sin ((b - 1 / 2 + 1 / (6 * T)) / 2)| := by
    rw [← evol_zero Z, hdist, sub_zero]
  refine ⟨?_, heval⟩
  rw [Prose.sharp_unit_step_expanded hT hU,
    Prose.sharp_evolution_endpoint_via_integral (Nat.cast_pos.mpr hT) hU,
    ← evol_add, hdist, heval]
  congr 3
  ring
end UnitaryProducts.PaperProof
