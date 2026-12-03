-- Prove2me | solution 1 for PI.IwaMeasEx.Gauge.ZetaZeros.trotter_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:34:47.747157+00:00
-- url     : https://prove2.me/submissions/c855c7de-182a-42c0-9fd9-c5f7300fe207

import Definitions.hex_7e.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RiemHaarOfSteps
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Theorems.hex_6a.hex_6d.Thm_PI_IwaMeasEx_Gauge_ZetaZeros_trotter
import Theorems.hex_20.hex_78.Thm_PI_IwaMeasEx_Gauge_ZetaZeros_entry_le_linftyA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Gauge PI.IwaMeasEx.Gauge.ZetaZeros
open Filter Topology Formalism.MainNotions.S
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace PI.IwaMeasEx.Gauge.ZetaZeros
theorem _root_.solution {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    Tendsto (fun k : ℕ => ((NormedSpace.exp ((k : ℝ)⁻¹ • A) * NormedSpace.exp ((k : ℝ)⁻¹ • B)) ^ k) i j)
      atTop (𝓝 (NormedSpace.exp (A + B) i j)) := by
  have : Nonempty (Fin n) := ⟨i⟩
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℝ _
  have h := trotter (𝔸 := Matrix (Fin n) (Fin n) ℂ) A B
  rw [tendsto_iff_norm_sub_tendsto_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h
  rw [← Matrix.sub_apply]
  exact entry_le_linftyA _ i j
end PI.IwaMeasEx.Gauge.ZetaZeros
